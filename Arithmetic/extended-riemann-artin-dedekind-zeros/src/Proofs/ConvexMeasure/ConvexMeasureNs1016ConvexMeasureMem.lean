module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1016
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_mem_of_measurable_disjoint_lem {T : Type} [Fintype T] {S : Set ℝ} (hS : MeasurableSet S) (g : T → ℝ → ℝ)
    (hg : ∀ t, Measurable (g t)) (hB : ∀ t, ∃ B : ℝ, ∀ μ ∈ S, |g t μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set ℝ), (∀ i, MeasurableSet (V i)) ∧
      Pairwise (Function.onFun Disjoint V) ∧ (⋃ i, V i) = S ∧ ∀ t i, ∃ z : ℤ, ∀ μ ∈ V i, ⌊g t μ⌋ = z := by
  classical
  choose B hB using hB
  let K : T → ℕ := fun t => ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance,
    fun σ => S ∩ ⋂ t, (fun μ => ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t}, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hS.inter (MeasurableSet.iInter fun t => (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _))
  · intro σ τ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Set.disjoint_left]
    intro μ h1 h2
    apply coeff_ne_zero_of_val_lem
    funext t
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    apply Fin.ext
    omega
  · ext μ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, h⟩
      exact h.1
    · intro hμ
      have hlo : ∀ t, 0 ≤ ⌊g t μ⌋ + (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).1
        have h2 := Int.lt_floor_add_one (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (-(K t : ℝ)) < ⌊g t μ⌋ := by simp only [K]; push_cast; linarith
        have : -(K t : ℤ) < ⌊g t μ⌋ := by exact_mod_cast this
        omega
      have hhi : ∀ t, ⌊g t μ⌋ < (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).2
        have h2 := Int.floor_le (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (⌊g t μ⌋ : ℝ) < K t := by simp only [K]; push_cast; linarith
        exact_mod_cast this
      refine ⟨fun t => ⟨(⌊g t μ⌋ + K t).toNat, by have := hlo t; have := hhi t; omega⟩, hμ, ?_⟩
      refine Set.mem_iInter.2 fun t => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := hlo t
      omega
  · intro t σ
    refine ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ => ?_⟩
    have e := Set.mem_iInter.1 hμ.2 t
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e

omit [Fact p.Prime] in
theorem integral_le_of_measurable_lem_2 (X : Set ℝ) (hX : MeasurableSet X) : zmodDef_38 p X ≤ volume (X ∩ Set.Ico 1 (p : ℝ)) := by
  unfold zmodDef_38
  rw [withDensity_apply _ hX, Measure.restrict_restrict hX]
  calc ∫⁻ a in X ∩ Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in X ∩ Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' (hX.inter measurableSet_Ico) fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.2.1)
    _ = volume (X ∩ Set.Ico 1 (p : ℝ)) := setLIntegral_one _

omit [Fact p.Prime] in
theorem measurable_integral_le_lem_2 : IsFiniteMeasure (zmodDef_38 p) := by
  constructor
  refine lt_of_le_of_lt (integral_le_of_measurable_lem_2 _ MeasurableSet.univ) ?_
  simp [Real.volume_Ico]

omit [Fact p.Prime] in
theorem measurable_prime_le_lem : (zmodDef_38 p).real Set.univ ≤ p := by
  refine ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) ?_
  refine (integral_le_of_measurable_lem_2 _ MeasurableSet.univ).trans ?_
  rw [Set.univ_inter, Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_42 {U : Set ℝ} (hU : IsOpen U) (coeff_ne_zero_of_val_lem : U.Nonempty) (hI : U ⊆ Set.Ioo 1 (p : ℝ)) :
    0 < zmodDef_38 p U := by
  rw [pos_iff_ne_zero]
  intro h0
  unfold zmodDef_38 at h0
  rw [withDensity_apply_eq_zero' (by fun_prop), Measure.restrict_apply' measurableSet_Ico] at h0
  have hsub : U ⊆ ({x | ENNReal.ofReal x⁻¹ ≠ 0} ∩ U) ∩ Set.Ico 1 (p : ℝ) := by
    intro x hx
    have hx1 := (hI hx).1
    have hx2 := (hI hx).2
    refine ⟨⟨?_, hx⟩, hx1.le, hx2⟩
    simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (by linarith)
  exact (hU.measure_pos volume coeff_ne_zero_of_val_lem).ne' (measure_mono_null hsub h0)

omit [Fact p.Prime] in
theorem artin_galois_le_of_val_lem {U : Set ℝ} (hI : U ⊆ Set.Ioo 1 (p : ℝ)) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ (p : ℝ).toNNReal := by
  unfold artinGaloisDef_1432
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (hI h).2.le
  · rw [Set.indicator_of_notMem h]
    exact zero_le

theorem convex_measure_lt_lem_412 {U : Set ℝ} (hU : IsOpen U) (coeff_ne_zero_of_val_lem : U.Nonempty) (hI : U ⊆ Set.Ioo 1 (p : ℝ)) :
    0 < primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have := measurable_integral_le_lem_2 (p := p)
  have hm : Measurable (artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU.measurableSet
  unfold primeIntegralPrimeDef
  rw [integral_pos_iff_support_of_nonneg (fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
  · refine lt_of_lt_of_le (convex_measure_lt_lem_42 hU coeff_ne_zero_of_val_lem hI) (measure_mono ?_)
    intro x hx
    have hx1 := (hI hx).1
    simp only [Function.mem_support, ne_eq]
    have : artinGaloisDef_1432 U x = x.toNNReal := by unfold artinGaloisDef_1432; exact Set.indicator_of_mem hx _
    rw [this]
    have : (0 : ℝ) < x := by linarith
    positivity
  · refine Integrable.mono' (integrable_const (((p : ℝ).toNNReal : ℝ) * ((p : ℝ).toNNReal : ℝ)))
      (hm.coe_nnreal_real.mul hm.coe_nnreal_real).aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    exact mul_le_mul (NNReal.coe_le_coe.2 (artin_galois_le_of_val_lem hI μ)) (NNReal.coe_le_coe.2 (artin_galois_le_of_val_lem hI μ))
      (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

theorem disjoint_subset_of_compact_lem {ι : Type} [Finite ι] (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (Function.onFun Disjoint K)) :
    ∃ W : ι → Set ℝ, (∀ i, IsOpen (W i) ∧ K i ⊆ W i) ∧ Pairwise (Function.onFun Disjoint W) := by
  classical
  have h : ∀ i j, ∃ A B : Set ℝ, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧ (i ≠ j → Disjoint A B) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.subset_univ _, Set.subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨A, B, hA, hB, hKA, h_step_hyp_46810, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨A, B, hA, hB, hKA, h_step_hyp_46810, fun _ => hAB⟩
  choose A B hA hB hKA h_step_hyp_46810 hAB using h
  refine ⟨fun i => (⋂ j, A i j) ∩ ⋂ j, B j i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (isOpen_iInter_of_finite fun j => hA i j).inter (isOpen_iInter_of_finite fun j => hB j i)
  · exact Set.subset_inter (Set.subset_iInter fun j => hKA i j) (Set.subset_iInter fun j => h_step_hyp_46810 j i)
  · intro i j hij
    refine Disjoint.mono ?_ ?_ (hAB i j hij)
    · exact Set.inter_subset_left.trans (Set.iInter_subset _ j)
    · exact Set.inter_subset_right.trans (Set.iInter_subset _ i)

theorem sum_eq_of_disjoint_lem {ι : Type} [Fintype ι] {U : ι → Set ℝ} (hd : Pairwise (Function.onFun Disjoint U))
    (c : ι → ℝ≥0) {μ : ℝ} {k : ι} (hμ : μ ∈ U k) : ∑ l, c l * artinGaloisDef_1432 (U l) μ = c k * μ.toNNReal := by
  rw [Finset.sum_eq_single k]
  · unfold artinGaloisDef_1432; rw [Set.indicator_of_mem hμ]
  · intro l _ hl
    have : μ ∉ U l := fun h => Set.disjoint_left.1 (hd hl) h hμ
    unfold artinGaloisDef_1432; rw [Set.indicator_of_notMem this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem sum_eq_zero_lem_210 {ι : Type} [Fintype ι] {U : ι → Set ℝ} (c : ι → ℝ≥0) {μ : ℝ}
    (hμ : ∀ k, μ ∉ U k) : ∑ l, c l * artinGaloisDef_1432 (U l) μ = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold artinGaloisDef_1432; rw [Set.indicator_of_notMem (hμ l), mul_zero]

end ArtinDedekindLSeries.ConvexMeasureNs1016
