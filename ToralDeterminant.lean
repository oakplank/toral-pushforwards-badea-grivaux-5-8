import ToralKernel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Ring.GeomSum

open Function Finset Matrix
open scoped BigOperators

namespace CantorTransfers.Toral

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private def endMap (A : Matrix ι ι R) : AddMonoid.End (ι → R) :=
  A.mulVecLin.toAddMonoidHom

private theorem power_action (A : Matrix ι ι R) (v : ι → R) (n : ℕ) :
    (A^n).mulVec v = (endMap A ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,ih]
    rfl

private theorem sum_action (A : Matrix ι ι R) (v : ι → R) (n : ℕ) :
    (∑ i ∈ range n,A^i).mulVec v = orbitSum (endMap A) n v := by
  induction n with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [sum_range_succ,Matrix.add_mulVec,ih,power_action]
    simp only [orbitSum,sum_range_succ]
    rfl

/-- The determinant remains a unit over every finite commutative ring. -/
theorem matrix_geometric_det_unit [Fintype R] (A : Matrix ι ι R) (j : ℕ) :
    IsUnit (∑ i ∈ range ((Fintype.card (ι → R)).factorial*j+1), A^i).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨w,hw⟩ := (finite_orbit_sum_bijective (endMap A) j).surjective v
  exact ⟨w,(sum_action ..).trans hw⟩

/-- Uniform over all integer matrices of the indicated size, for every modulus. -/
theorem integer_det_coprime (q : ℕ) [NeZero q] (A : Matrix ι ι ℤ) (j : ℕ) :
    IsCoprime (q:ℤ) (∑ i ∈ range ((Fintype.card (ι → ZMod q)).factorial*j+1), A^i).det := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mp
  let r := Int.castRingHom (ZMod q)
  change IsUnit (r _)
  rw [r.map_det,map_sum]
  simp only [map_pow]
  exact matrix_geometric_det_unit _ _

/-- Along one progression the return determinant is its time-one value times
    an integer coprime to q. No nonsingularity of A modulo q is needed. -/
theorem toral_denominator_progression (q : ℕ) [NeZero q] :
    ∃ L : ℕ, 0<L ∧ ∀ (A : Matrix ι ι ℤ) (j : ℕ),
      ∃ u : ℤ, IsCoprime (q:ℤ) u ∧ (A^(L*j+1)-1).det = u*(A-1).det := by
  refine ⟨(Fintype.card (ι → ZMod q)).factorial, Nat.factorial_pos _, fun A j => ?_⟩
  refine ⟨_,integer_det_coprime q A j,?_⟩
  rw [← Matrix.det_mul, geom_sum_mul]

#print axioms matrix_geometric_det_unit
#print axioms integer_det_coprime
#print axioms toral_denominator_progression

end CantorTransfers.Toral
