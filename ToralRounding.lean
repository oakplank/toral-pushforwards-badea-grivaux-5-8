import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

open Matrix

namespace BG58

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rounding in any nonsingular integral basis: the error is that same matrix applied
to a vector in the half-unit cube. Applied to c (C^k-I)^m in the written proof. -/
theorem integer_basis_round (M : Matrix ι ι ℤ)
    (h : IsUnit (M.map (Int.castRingHom ℝ)).det) (t : ι → ℝ) :
    ∃ v : ι → ℤ, ∃ b : ι → ℝ, (∀ i, |b i| ≤ 1/2) ∧
      (fun i => ((M.mulVec v i : ℤ) : ℝ)) - t = (M.map (Int.castRingHom ℝ)).mulVec b := by
  let R := M.map (Int.castRingHom ℝ)
  have hu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 h
  obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hu) t
  let v : ι → ℤ := fun i => round (x i)
  let vr : ι → ℝ := fun i => (v i : ℝ)
  refine ⟨v, vr-x, ?_, ?_⟩
  · intro i
    change |↑(round (x i)) - x i| ≤ 1/2
    rw [abs_sub_comm]
    exact abs_sub_round _
  · have cast_action : (fun i => ((M.mulVec v i : ℤ) : ℝ)) = R.mulVec vr := by
      ext i
      simp [R, vr, Matrix.mulVec, dotProduct]
    rw [cast_action, ← hx, Matrix.mulVec_sub]

#print axioms integer_basis_round

end BG58
