import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

open Set Function MeasureTheory
open scoped ENNReal

namespace BG58

/-- Inside a semicircle, integer multiples have the same norm as their real lifts. -/
theorem short_circle_multiple (z : UnitAddCircle) (n : ℕ) (h : n * ‖z‖ ≤ 1 / 2) :
    ‖n • z‖ = n * ‖z‖ := by
  let r : ℝ := (AddCircle.equivIoc 1 (-(1/2 : ℝ)) z).val
  have hr : (r : UnitAddCircle) = z := AddCircle.coe_equivIoc ..
  have hbound := (AddCircle.equivIoc 1 (-(1/2 : ℝ)) z).property
  have habs : |r| ≤ 1/2 := abs_le.2 ⟨hbound.1.le, by dsimp [r]; linarith [hbound.2]⟩
  have eqabs (y : ℝ) (hy : |y| ≤ 1/2) : ‖(y : UnitAddCircle)‖ = |y| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hy)
  have hz : ‖z‖ = |r| := hr ▸ eqabs r habs
  rw [hz] at h ⊢
  rw [← hr, ← AddCircle.coe_nsmul, nsmul_eq_mul, eqabs]
  · simp
  · simpa [abs_mul] using h

private noncomputable def waitTime (δ : ℝ) (z : UnitAddCircle) : ℕ := ⌈3 * δ / ‖z‖⌉₊

private theorem wait_bounds {δ : ℝ} (hd : 0 < δ) {z : UnitAddCircle}
    (hz : 0 < ‖z‖) (hs : ‖z‖ ≤ δ) :
    3 * δ ≤ (waitTime δ z : ℝ) * ‖z‖ ∧ (waitTime δ z : ℝ) * ‖z‖ ≤ 4 * δ := by
  have h₁ := (div_le_iff₀ hz).1 (Nat.le_ceil (3 * δ / ‖z‖))
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * δ / ‖z‖)) hz
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hz), one_mul] at h₂
  exact ⟨h₁, by dsimp [waitTime]; linarith⟩

/-- Two putative visits, spaced at a positive multiple of the chosen waiting time, are
impossible. The step may be rational or irrational and can be arbitrarily close to zero. -/
theorem separated_circle_visits {δ : ℝ} (hd : 0 < δ) (M k : ℕ) (hk₁ : 0 < k)
    (hk₂ : k ≤ M) (hsmall : (M : ℝ) * (4 * δ) ≤ 1 / 2)
    (u z : UnitAddCircle) (hz : 0 < ‖z‖) (hs : ‖z‖ ≤ δ) (hu : ‖u‖ ≤ δ) :
    δ < ‖u + (k * waitTime δ z) • z‖ := by
  obtain ⟨h₁, h₂⟩ := wait_bounds hd hz hs
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk₁)
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk₂
  have ha : (↑(k * waitTime δ z) : ℝ) * ‖z‖ ≤ 1 / 2 := by
    rw [Nat.cast_mul, mul_assoc]
    exact (mul_le_mul hk' h₂ (by positivity) (by positivity)).trans hsmall
  have hb : 3 * δ ≤ (k : ℝ) * ((waitTime δ z : ℝ) * ‖z‖) := by
    exact h₁.trans (le_mul_of_one_le_left (by positivity) hk)
  have ht := norm_sub_le (u + (k * waitTime δ z) • z) u
  rw [add_sub_cancel_left, short_circle_multiple _ _ ha, Nat.cast_mul, mul_assoc] at ht
  linarith

/-- Uniform small-ball bound for any stationary system with a circle coordinate u and a
constant step z. This is the measure step on each neutral Jordan stratum. -/
theorem stationary_shear_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → X) (hF : MeasurePreserving F μ μ) (u z : X → UnitAddCircle)
    (hu : Measurable u) (hz : Measurable z)
    (hzF : ∀ x, z (F x) = z x) (huF : ∀ x, u (F x) = u x + z x)
    {δ : ℝ} (hd : 0 < δ) (M : ℕ) (hsmall : (M : ℝ) * (4 * δ) ≤ 1 / 2) :
    (M : ℝ≥0∞) * μ {x | 0 < ‖z x‖ ∧ ‖z x‖ ≤ δ ∧ ‖u x‖ ≤ δ} ≤ μ univ := by
  let E : Set X := {x | 0 < ‖z x‖ ∧ ‖z x‖ ≤ δ ∧ ‖u x‖ ≤ δ}
  let P := fun b : ℕ => {x : X | waitTime δ (z x) = b}
  have hzn : Measurable fun x => ‖z x‖ := continuous_norm.measurable.comp hz
  have hun : Measurable fun x => ‖u x‖ := continuous_norm.measurable.comp hu
  have he : MeasurableSet E := (measurableSet_lt measurable_const hzn).inter
    ((measurableSet_le hzn measurable_const).inter (measurableSet_le hun measurable_const))
  have hp : ∀ b, MeasurableSet (P b) := by
    intro b
    exact measurableSet_eq_fun ((measurable_const.div hzn).nat_ceil) measurable_const
  have hpd : Pairwise (Disjoint on P) := by
    intro i j hij
    exact disjoint_left.2 fun _ hi hj => hij (hi.symm.trans hj)
  have hzi (n : ℕ) (x : X) : z (F^[n] x) = z x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hzF, ih]
  have hui (n : ℕ) (x : X) : u (F^[n] x) = u x + n • z x := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', huF, ih, hzi, succ_nsmul, add_assoc]
  have hpiece (b : ℕ) : (M : ℝ≥0∞) * μ (E ∩ P b) ≤ μ (P b) := by
    let Q := fun j : Fin M => F^[j.val * b] ⁻¹' (E ∩ P b)
    have him (j : Fin M) : MeasurableSet (Q j) :=
      (hF.iterate _).measurable (he.inter (hp b))
    have hsub (j : Fin M) : Q j ⊆ P b := by
      intro x hx
      have hx₂ : waitTime δ (z (F^[j.val * b] x)) = b := hx.2
      change waitTime δ (z x) = b
      simpa only [hzi] using hx₂
    have hlt (i j : Fin M) (hij : i < j) : Disjoint (Q i) (Q j) := by
      apply disjoint_left.2
      intro x hi hj
      let y := F^[i.val * b] x
      have hb : waitTime δ (z y) = b := hi.2
      obtain ⟨hzp, hzs, hus⟩ := hi.1
      have hr := separated_circle_visits hd M (j.val - i.val) (Nat.sub_pos_of_lt hij)
        (by have := j.isLt; omega) hsmall (u y) (z y) hzp hzs hus
      rw [hb] at hr
      have hidx : j.val * b = (j.val - i.val) * b + i.val * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hij)]
      have hju : ‖u (F^[j.val*b] x)‖ ≤ δ := hj.1.2.2
      rw [hidx, iterate_add_apply, hui] at hju
      exact hr.not_ge hju
    have hdis : Pairwise (Disjoint on Q) := by
      intro i j hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt i j h
      · exact (hlt j i h).symm
    calc
      (M : ℝ≥0∞) * μ (E ∩ P b) = ∑ j : Fin M, μ (Q j) := by
        have hval (j : Fin M) : μ (Q j) = μ (E ∩ P b) :=
          (hF.iterate _).measure_preimage (he.inter (hp b)).nullMeasurableSet
        simp [hval]
      _ = μ (⋃ j, Q j) := by rw [measure_iUnion hdis him, tsum_fintype]
      _ ≤ μ (P b) := measure_mono (iUnion_subset hsub)
  have hcover : E = ⋃ b, E ∩ P b := by
    ext x
    simp [P]
  change (M : ℝ≥0∞) * μ E ≤ μ univ
  calc
    _ ≤ (M : ℝ≥0∞) * ∑' b, μ (E ∩ P b) := by
      gcongr
      calc
        μ E = μ (⋃ b, E ∩ P b) := congrArg (fun V => μ V) hcover
        _ ≤ _ := measure_iUnion_le _
    _ = ∑' b, (M : ℝ≥0∞) * μ (E ∩ P b) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b, μ (P b) := ENNReal.tsum_le_tsum hpiece
    _ = μ (⋃ b, P b) := (measure_iUnion hpd hp).symm
    _ ≤ μ univ := measure_mono (subset_univ _)

#print axioms separated_circle_visits
#print axioms stationary_shear_bound

private theorem last_nonzero {G : Type*} [Zero G] (v : ℕ → G) (hv : v 0 ≠ 0)
    (p : ℕ) (hp : v p = 0) : ∃ r < p, v r ≠ 0 ∧ v (r+1) = 0 := by
  induction p with
  | zero => exact (hv hp).elim
  | succ p ih =>
    by_cases h : v p = 0
    · obtain ⟨r, hr, ha⟩ := ih h
      exact ⟨r, by omega, ha⟩
    · exact ⟨p, by omega, h, hp⟩

private theorem unipotent_inj {G : Type*} [AddCommGroup G] (D : AddMonoid.End G)
    (p : ℕ) (hp : D ^ p = 0) : Injective (fun x => x + D x) := by
  change Injective ((1 + D : AddMonoid.End G) : G → G)
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  change x + D x = 0 at hx
  have down (n : ℕ) : (D ^ n) x = 0 → x = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      apply ih
      have ht := congrArg (D ^ n) hx
      rw [map_add, map_zero] at ht
      rw [pow_succ] at hn
      change (D ^ n) (D x) = 0 at hn
      simpa [hn] using ht
  apply down p
  rw [hp]
  rfl

/-- All nilpotent Jordan depths at once. A point in the small torus ball provided by
the written proof satisfies the coordinate bounds in this event. This estimate applies to
every stationary law and any equivariant projection, including noninvertible source maps. -/
theorem stationary_nilpotent_bound {X : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (F : X → X) (hF : MeasurePreserving F μ μ)
    (π : X → UnitAddTorus (Fin d)) (hπ : Measurable π)
    (D : AddMonoid.End (UnitAddTorus (Fin d))) (hD : Measurable D)
    (p : ℕ) (hNil : D^p = 0) (hπF : ∀ x, π (F x) = π x + D (π x))
    {δ : ℝ} (hd : 0 < δ) (M : ℕ) (hs : (M : ℝ) * (4 * δ) ≤ 1 / 2) :
    (M : ℝ≥0∞) * μ {x | D (π x) ≠ 0 ∧
        ∀ r ≤ p, ∀ i : Fin d, ‖((D^r) (π x)) i‖ ≤ δ} ≤
      ((p*d : ℕ) : ℝ≥0∞) * μ univ := by
  classical
  let V (n : ℕ) (x : X) := (D^n) (π x)
  have hzero (x : X) : V p x = 0 := by
    change (D^p) (π x) = 0
    rw [hNil]
    rfl
  have hsucc (n : ℕ) (x : X) : V (n+1) x = D (V n x) := by
    simp only [V, pow_succ']
    rfl
  have hm (n : ℕ) : Measurable (V n) := by
    induction n with
    | zero => simpa [V] using hπ
    | succ n ih =>
      change Measurable (fun x => V (n+1) x)
      simp only [hsucc]
      exact hD.comp ih
  have hstep (n : ℕ) (x : X) : V n (F x) = V n x + V (n+1) x := by
    change (D^n) (π (F x)) = (D^n) (π x) + (D^(n+1)) (π x)
    rw [hπF, map_add, pow_succ]
    rfl
  let P := fun r => {x : X | V (r+2) x = 0}
  have hP (r : ℕ) : MeasurableSet (P r) := measurableSet_eq_fun (hm _) measurable_const
  have hinv (r : ℕ) (x : X) : F x ∈ P r ↔ x ∈ P r := by
    change V (r+2) (F x) = 0 ↔ V (r+2) x = 0
    rw [hstep, hsucc (r+2) x]
    exact ⟨fun he => unipotent_inj D p hNil (he.trans (by simp)), by intro hh; simp [hh]⟩
  let coord (r n : ℕ) (i : Fin d) (x : X) : UnitAddCircle :=
    if x ∈ P r then (V n x) i else 0
  have hme (r n : ℕ) (i : Fin d) : Measurable (coord r n i) :=
    Measurable.ite (hP r) ((measurable_pi_apply i).comp (hm n)) measurable_const
  let E (j : Fin p × Fin d) := {x : X |
    0 < ‖coord j.1 (j.1.val+1) j.2 x‖ ∧ ‖coord j.1 (j.1.val+1) j.2 x‖ ≤ δ ∧
    ‖coord j.1 j.1 j.2 x‖ ≤ δ}
  have hpiece (j : Fin p × Fin d) : (M : ℝ≥0∞) * μ (E j) ≤ μ univ := by
    apply stationary_shear_bound μ F hF _ _ (hme ..) (hme ..) _ _ hd M hs
    · intro x
      by_cases hx : x ∈ P j.1
      · have hv : V (j.1.val+2) x = 0 := hx
        simp [coord, (hinv _ x).2 hx, hx, hstep, hv]
      · simp [coord, hx, mt (hinv _ x).1 hx]
    · intro x
      by_cases hx : x ∈ P j.1
      · simp [coord, (hinv _ x).2 hx, hx, hstep]
      · simp [coord, hx, mt (hinv _ x).1 hx]
  let Z := {x : X | D (π x) ≠ 0 ∧ ∀ r ≤ p, ∀ i : Fin d, ‖V r x i‖ ≤ δ}
  have hc : Z ⊆ ⋃ j, E j := by
    intro x hx
    obtain ⟨hnz, hb⟩ := hx
    have h0 : V (0+1) x ≠ 0 := by simpa [V] using hnz
    have hlast : V (p+1) x = 0 := by rw [hsucc, hzero, map_zero]
    obtain ⟨r, hr, hrn, hre⟩ := last_nonzero (fun n => V (n+1) x) h0 p hlast
    obtain ⟨i, hi⟩ : ∃ i, V (r+1) x i ≠ 0 := by
      by_contra! h
      exact hrn (funext h)
    have hpx : x ∈ P r := hre
    refine mem_iUnion.2 ⟨(⟨r, hr⟩,i), ?_⟩
    exact (by simpa [E, coord, hpx] using
      (show 0 < ‖V (r+1) x i‖ ∧ ‖V (r+1) x i‖ ≤ δ ∧ ‖V r x i‖ ≤ δ from
        ⟨norm_pos_iff.2 hi, hb _ (by omega) i, hb _ hr.le i⟩))
  change (M : ℝ≥0∞) * μ Z ≤ _
  calc
    _ ≤ (M : ℝ≥0∞) * ∑' j, μ (E j) := by
      gcongr
      exact (measure_mono hc).trans (measure_iUnion_le _)
    _ = ∑' j, (M : ℝ≥0∞) * μ (E j) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' _ : Fin p × Fin d, μ univ := ENNReal.tsum_le_tsum hpiece
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

#print axioms stationary_nilpotent_bound

end BG58
