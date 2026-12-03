import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Function Finset

namespace CantorTransfers.Toral

/-- Geometric sums of an endomorphism on a finite abelian group. -/
def orbitSum {G : Type*} [AddCommGroup G] (f : AddMonoid.End G) (n : ℕ) : AddMonoid.End G :=
  ∑ j ∈ range n, f^j

private theorem orbitSum_succ {G : Type*} [AddCommGroup G] (f : AddMonoid.End G) (n : ℕ) :
    orbitSum f (n+1) = orbitSum f n + f^n := by
  simp [orbitSum, sum_range_succ]

private theorem telescopes {G : Type*} [AddCommGroup G] (f : AddMonoid.End G) (x : G) (n : ℕ) :
    f (orbitSum f n x) - orbitSum f n x = (f^n) x - x := by
  induction n with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [orbitSum_succ, pow_succ']
    change f ((orbitSum f n) x + (f^n) x) - (_ + _) = _
    rw [map_add]
    change f (orbitSum f n x) + f ((f^n) x) - (orbitSum f n x + (f^n) x) =
      f ((f^n) x) - x
    calc
      _ = (f (orbitSum f n x) - orbitSum f n x) + (f ((f^n) x) - (f^n) x) := by abel
      _ = _ := by rw [ih]; abel

private theorem fixed_of_late_period {G : Type*} [Fintype G] (f : G → G) (j : ℕ) {x : G}
    (h : IsPeriodicPt f ((Fintype.card G).factorial*j+1) x) : f x=x := by
  have hmem : x ∈ periodicPts f := mk_mem_periodicPts (by omega) h
  have hfac := isPeriodicPt_factorial_card_of_mem_periodicPts hmem
  have hprev : f^[((Fintype.card G).factorial*j)] x=x :=
    hfac.mul_const j
  change f^[((Fintype.card G).factorial*j+1)] x = x at h
  rwa [iterate_succ_apply', hprev] at h

/-- The orbit sum at one plus any multiple of the factorial of the group size
    is a bijection, even if the original endomorphism has a kernel. -/
theorem finite_orbit_sum_bijective {G : Type*} [AddCommGroup G] [Fintype G]
    (f : AddMonoid.End G) (j : ℕ) :
    Bijective (orbitSum f ((Fintype.card G).factorial*j+1)) := by
  let n := (Fintype.card G).factorial*j+1
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have ht := telescopes f x n
  change orbitSum f n x=0 at hx
  rw [hx,map_zero,sub_self] at ht
  have hperiod : IsPeriodicPt f n x := by
    change f^[n] x = x
    simpa [AddMonoid.End.coe_pow] using (sub_eq_zero.mp ht.symm)
  have hfx : f x=x := fixed_of_late_period f j hperiod
  have hxsum_all : ∀ m : ℕ, orbitSum f m x=m • x := by
    intro m
    induction m with
    | zero => simp [orbitSum]
    | succ m ih =>
      rw [orbitSum_succ]
      change orbitSum f m x + (f^m) x = (m+1) • x
      have he : (f^m) x=x := (show IsFixedPt f x from hfx).iterate m
      rw [ih,he,add_nsmul,one_nsmul]
  have hdvd : Fintype.card G ∣ (Fintype.card G).factorial :=
    Nat.dvd_factorial Fintype.card_pos le_rfl
  obtain ⟨k,hk⟩ := hdvd
  have hkill : ((Fintype.card G).factorial*j) • x=0 := by
    rw [hk, Nat.mul_comm (Fintype.card G) k, mul_assoc, Nat.mul_comm (Fintype.card G) j,
      ← mul_assoc, mul_nsmul, card_nsmul_eq_zero]
  rw [hxsum_all n] at hx
  simpa [n,add_nsmul,hkill] using hx

#print axioms finite_orbit_sum_bijective

end CantorTransfers.Toral
