import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace BG58

section Category

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Countable I]

def late (F : ℕ → X → Y) (G : Set Y) (N : ℕ) : Set X :=
  {x | ∃ n ≥ N, F n x ∈ G}

/-- A single observable is fixed on a smaller open patch for all late times.
The point, and the return time for that point, may depend on the test neighborhood. -/
def LocalWitness (F : ℕ → X → Y) (G : I → Set Y) : Prop :=
  ∀ O : Set X, IsOpen O → O.Nonempty →
    ∃ i V, IsOpen V ∧ V.Nonempty ∧ V ⊆ O ∧
      ∀ (W : Set X), IsOpen W → W.Nonempty → W ⊆ V →
        ∀ N, ∃ x ∈ W, ∃ n ≥ N, F n x ∈ G i

theorem generic_nonconvergence (F : ℕ → X → Y) (hF : ∀ n, Continuous (F n))
    (G : I → Set Y) (hG : ∀ i, IsOpen (G i)) (y : Y)
    (hy : ∀ i, y ∉ closure (G i)) (hW : LocalWitness F G) :
    ∀ᶠ x in residual X, ¬ Tendsto (fun n => F n x) atTop (𝓝 y) := by
  let T := fun i N => late F (G i) N
  let D := fun i => interior (⋂ N, closure (T i N))
  have ht : ∀ i N, IsOpen (T i N) := by
    intro i N
    have he : T i N = ⋃ n : {n : ℕ // N ≤ n}, F n ⁻¹' G i := by
      ext x
      simp [T, late]
    rw [he]
    exact isOpen_iUnion fun n => (hG i).preimage (hF n)
  have hd : Dense (⋃ i, D i) := by
    apply dense_iff_inter_open.2
    intro O ho hne
    obtain ⟨i, V, hv, ⟨x, hx⟩, hvo, hw⟩ := hW O ho hne
    have hvd : V ⊆ D i := by
      apply interior_maximal _ hv
      intro z hz
      apply mem_iInter.2
      intro N
      apply mem_closure_iff.2
      intro J hj hzj
      obtain ⟨w, hwj, n, hn, hh⟩ :=
        hw (J ∩ V) (hj.inter hv) ⟨z, hzj, hz⟩ inter_subset_right N
      exact ⟨w, hwj.1, n, hn, hh⟩
    exact ⟨x, hvo hx, mem_iUnion.2 ⟨i, hvd hx⟩⟩
  have hg : (⋃ i, D i) ∈ residual X :=
    residual_of_dense_open (isOpen_iUnion fun _ => isOpen_interior) hd
  have hb : ∀ᶠ x in residual X, ∀ i N, x ∈ coborder (T i N) := by
    exact eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun N =>
      coborder_mem_residual (ht i N).isLocallyClosed
  filter_upwards [hg, hb] with x hx hx'
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  intro hc
  have hev := hc.eventually (isClosed_closure.isOpen_compl.mem_nhds (hy i))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hcl := mem_iInter.1 (interior_subset hi) N
  have hhit := hx' i N
  rw [coborder_eq_union_closure_compl] at hhit
  obtain ⟨n, hn, hnx⟩ := hhit.resolve_right (fun hn => hn hcl)
  exact hN n hn (subset_closure hnx)

end Category

abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- Integer rows act on column vectors in the product of d unit circles. -/
def torMap {d : ℕ} (M : Mat d) (x : Tor d) (i : Fin d) : UnitAddCircle :=
  ∑ j, M i j • x j

theorem continuous_torMap {d : ℕ} (M : Mat d) : Continuous (torMap M) := by
  apply continuous_pi
  intro i
  unfold torMap
  fun_prop

def grid (d q : ℕ) : Set (Tor d) := {x | ∀ i, (q : ℤ) • x i = 0}

/-- A forward invariant measurable set splits a finite stationary measure into two
stationary parts. The source map need not be invertible. -/
theorem stationary_restrictions {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (F : X → X) (hF : MeasurePreserving F μ μ)
    (H : Set X) (hH : MeasurableSet H) (hfwd : H ⊆ F ⁻¹' H) :
    MeasurePreserving F (μ.restrict H) (μ.restrict H) ∧
      MeasurePreserving F (μ.restrict Hᶜ) (μ.restrict Hᶜ) := by
  have he : H =ᵐ[μ] F ⁻¹' H :=
    ae_eq_of_subset_of_measure_ge hfwd (hF.measure_preimage hH.nullMeasurableSet).le
      hH.nullMeasurableSet (measure_ne_top _ _)
  have hc : Hᶜ =ᵐ[μ] F ⁻¹' Hᶜ := by
    filter_upwards [he] with x hx
    exact congrArg Not hx
  constructor
  · exact (congrArg (fun m => MeasurePreserving F m (μ.restrict H))
      (Measure.restrict_congr_set he)).mpr (hF.restrict_preimage hH)
  · exact (congrArg (fun m => MeasurePreserving F m (μ.restrict Hᶜ))
      (Measure.restrict_congr_set hc)).mpr (hF.restrict_preimage hH.compl)

/-- The return times work for every point on the grid, and therefore simultaneously for
all measures carried by it, including unnormalized positive parts of invariant laws. -/
theorem toral_grid_return {d : ℕ} (B : Mat d) (q : ℕ) [NeZero q]
    (hcop : IsCoprime (q : ℤ) B.det) (N : ℕ) :
    ∃ n ≥ N, (∀ x ∈ grid d q, torMap (B^n) x = x) ∧
      ∀ ρ : Measure (Tor d), (∀ᵐ x ∂ρ, x ∈ grid d q) → Measure.map (torMap (B^n)) ρ = ρ := by
  let f := Int.castRingHom (ZMod q)
  let R : Mat d →+* Matrix (Fin d) (Fin d) (ZMod q) := f.mapMatrix
  have huh : IsUnit ((R B).det) := by
    change IsUnit (f.mapMatrix B).det
    rw [← f.map_det]
    exact (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 hcop
  obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det _).2 huh
  let n := orderOf w * N
  have hn : N ≤ n := Nat.le_mul_of_pos_left N (orderOf_pos w)
  have hm : R (B ^ n) = R 1 := by
    rw [map_pow, map_one, ← hw, ← Units.val_pow_eq_pow_val]
    simp [n, pow_mul, pow_orderOf_eq_one]
  have hpoint (x : Tor d) (hx : x ∈ grid d q) : torMap (B^n) x = x := by
    have hcoeff (i j : Fin d) : ((B^n) i j) • x j = ((1 : Mat d) i j) • x j := by
      have he := congrArg (fun M : Matrix (Fin d) (Fin d) (ZMod q) => M i j) hm
      change (((B^n) i j : ℤ) : ZMod q) = (((1 : Mat d) i j : ℤ) : ZMod q) at he
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 he.symm
      apply sub_eq_zero.mp
      rw [← sub_smul, hc, mul_comm (q : ℤ), mul_smul, hx j, smul_zero]
    ext i
    change (∑ j, ((B^n) i j) • x j) = x i
    simp only [hcoeff]
    simp [Matrix.one_apply, ite_smul]
  refine ⟨n, hn, hpoint, ?_⟩
  intro ρ hρ
  exact (Measure.map_congr (hρ.mono fun x hx => hpoint x hx)).trans Measure.map_id'

noncomputable def push {d : ℕ} (M : Mat d) (μ : ProbabilityMeasure (Tor d)) :
    ProbabilityMeasure (Tor d) :=
  μ.map (continuous_torMap M).measurable.aemeasurable

abbrev Invariant {d : ℕ} (A : Mat d) := {μ : ProbabilityMeasure (Tor d) // push A μ = μ}

noncomputable def haar (d : ℕ) : ProbabilityMeasure (Tor d) :=
  ⟨Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)),
    inferInstance⟩

def Atomless {d : ℕ} (μ : ProbabilityMeasure (Tor d)) : Prop :=
  ∀ x : Tor d, μ.toMeasure {x} = 0

/-- A weak limit can only gain an atom when the location of that atom also converges.
Compactness makes the projection to measures a closed map. -/
theorem isOpen_small_atoms (d : ℕ) (s : ℝ≥0∞) :
    IsOpen {μ : ProbabilityMeasure (Tor d) | ∀ x, μ.toMeasure {x} < s} := by
  let Q : Set (ProbabilityMeasure (Tor d) × Tor d) := {p | s ≤ p.1.toMeasure {p.2}}
  have hc : IsClosed Q := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.2
    rintro ⟨μ, x⟩ hx
    have hlt : μ.toMeasure {x} < s := lt_of_not_ge hx
    obtain ⟨U, hU, ho, hmass⟩ := Set.exists_isOpen_lt_of_lt ({x} : Set (Tor d)) s hlt
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds (hU (mem_singleton x)))
    have hb : ∀ᶠ ν : ProbabilityMeasure (Tor d) in 𝓝 μ, ν.toMeasure K < s :=
      eventually_lt_of_limsup_lt
        ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hKc).trans_lt
            ((measure_mono hKU).trans_lt hmass))
    apply mem_nhds_prod_iff.2
    refine ⟨_, hb, K, hK, ?_⟩
    rintro ⟨ν, y⟩ ⟨hν, hy⟩
    exact not_le.mpr ((measure_mono (singleton_subset_iff.2 hy)).trans_lt hν)
  have hproj := isClosedMap_fst_of_compactSpace Q hc
  have he : {μ : ProbabilityMeasure (Tor d) | ∀ x, μ.toMeasure {x} < s} =
      (Prod.fst '' Q)ᶜ := by
    ext μ
    simp [Q, Set.mem_image, not_le]
  rw [he]
  exact hproj.isOpen_compl

theorem residual_atomless_of_dense_small_atoms {d : ℕ} (A : Mat d)
    (h : ∀ n : ℕ, Dense {μ : Invariant A | ∀ x, μ.val.toMeasure {x} < (n : ℝ≥0∞)⁻¹}) :
    ∀ᶠ μ : Invariant A in residual (Invariant A), Atomless μ.val := by
  have he : ∀ᶠ μ : Invariant A in residual (Invariant A),
      ∀ (n : ℕ) (x : Tor d), μ.val.toMeasure {x} < (n : ℝ≥0∞)⁻¹ :=
    eventually_countable_forall.2 fun n =>
      residual_of_dense_open ((isOpen_small_atoms d _).preimage continuous_subtype_val) (h n)
  filter_upwards [he] with μ hm x
  by_contra hn
  obtain ⟨n, hlt⟩ := ENNReal.exists_inv_nat_lt hn
  exact hlt.asymm (hm n x)

def Answer {d : ℕ} (A B : Mat d) : Prop :=
  ∀ᶠ μ : Invariant A in residual (Invariant A),
    Atomless μ.val ∧ ¬ Tendsto (fun n : ℕ => push (B ^ n) μ.val) atTop (𝓝 (haar d))

/-- The literal published quantifiers. This definition is not an unconditional proof. -/
def Question58 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ A B : Mat d, A.det ≠ 0 → B.det ≠ 0 → Answer A B

/-- The analytic lemmas in the written proof supply these two premises. The conclusion uses
the actual weak topology on toral probability measures, integer matrix powers and Haar. -/
theorem answer_of_local_witness {d : ℕ} (A B : Mat d) {I : Type*} [Countable I]
    (G : I → Set (ProbabilityMeasure (Tor d))) (hG : ∀ i, IsOpen (G i))
    (hy : ∀ i, haar d ∉ closure (G i))
    (hw : LocalWitness (fun n (μ : Invariant A) => push (B ^ n) μ.val) G)
    (hsmall : ∀ n : ℕ, Dense {μ : Invariant A | ∀ x, μ.val.toMeasure {x} < (n : ℝ≥0∞)⁻¹}) :
    Answer A B := by
  apply (residual_atomless_of_dense_small_atoms A hsmall).and
  apply generic_nonconvergence _ _ G hG (haar d) hy hw
  intro n
  exact (ProbabilityMeasure.continuous_map (continuous_torMap (B ^ n))).comp
    continuous_subtype_val

/-- A return of the grid part alone suffices. The rest of the measure may move freely.
The sets D and K can be the open and closed balls used in the written proof. -/
theorem answer_of_grid_patches {d : ℕ} (A B : Mat d) {I : Type*} [Countable I]
    (D K : I → Set (Tor d)) (a : I → ℝ≥0∞)
    (hD : ∀ i, IsOpen (D i)) (hK : ∀ i, IsClosed (K i)) (hsub : ∀ i, D i ⊆ K i)
    (hm : ∀ i, (haar d).toMeasure (K i) < a i)
    (hpatch : ∀ O : Set (Invariant A), IsOpen O → O.Nonempty →
      ∃ i V, IsOpen V ∧ V.Nonempty ∧ V ⊆ O ∧
        ∀ W : Set (Invariant A), IsOpen W → W.Nonempty → W ⊆ V →
          ∃ μ ∈ W, ∃ q : ℕ, 0 < q ∧ IsCoprime (q : ℤ) B.det ∧
            a i < μ.val.toMeasure (D i ∩ grid d q))
    (hsmall : ∀ n : ℕ, Dense {μ : Invariant A | ∀ x, μ.val.toMeasure {x} < (n : ℝ≥0∞)⁻¹}) :
    Answer A B := by
  let G := fun i => {ρ : ProbabilityMeasure (Tor d) | a i < ρ.toMeasure (D i)}
  have ho (i : I) : IsOpen (G i) := by
    apply isOpen_iff_mem_nhds.2
    intro ρ hρ
    exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hρ
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id (hD i)))
  have hsep (i : I) : haar d ∉ closure (G i) := by
    have hn : ∀ᶠ ρ : ProbabilityMeasure (Tor d) in 𝓝 (haar d), ρ.toMeasure (K i) < a i :=
      eventually_lt_of_limsup_lt
        ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id (hK i)).trans_lt (hm i))
    intro hcl
    obtain ⟨ρ, hρ, hg⟩ := mem_closure_iff_nhds.1 hcl _ hn
    exact (lt_of_lt_of_le hg (measure_mono (hsub i))).asymm hρ
  apply answer_of_local_witness A B G ho hsep _ hsmall
  intro O hO hOn
  obtain ⟨i, V, hv, hvn, hvo, hw⟩ := hpatch O hO hOn
  refine ⟨i, V, hv, hvn, hvo, ?_⟩
  intro W hW hWn hWV N
  obtain ⟨μ, hμ, q, hq, hcop, hmass⟩ := hw W hW hWn hWV
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨n, hn, hfix, -⟩ := toral_grid_return B q hcop N
  refine ⟨μ, hμ, n, hn, ?_⟩
  change a i < (μ.val.map _).toMeasure (D i)
  rw [ProbabilityMeasure.map_apply' _ _ (hD i).measurableSet]
  apply hmass.trans_le (measure_mono ?_)
  intro x hx
  change torMap (B ^ n) x ∈ D i
  rw [hfix x hx.2]
  exact hx.1

#print axioms generic_nonconvergence
#print axioms stationary_restrictions
#print axioms toral_grid_return
#print axioms isOpen_small_atoms
#print axioms residual_atomless_of_dense_small_atoms
#print axioms answer_of_local_witness
#print axioms answer_of_grid_patches

end BG58
