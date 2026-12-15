module
public import Proofs.CoreArithmetic.MatrixLinearNs370GeneralPosition
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableEq40Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open MatrixLinearNs370 ArtinGaloisNs1612

def matrix_linear_eq_lem_80 (p : ℕ) : Set ℝ := Set.Ioo 1 p
def CombinatoricsGraphNs812 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := ConvexMeasureNs1140 p γ ∧ ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0
def artinGaloisDef_1432 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def primeDef_52 (p : ℕ) : ℝ → ℝ≥0 := (matrix_linear_eq_lem_80 p).indicator 1
def primeIntegralPrimeDef (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p
def primeIntegralPrimeDef_2 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂zmodDef_38 p
def primeIntegralPrimeDef_4 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂zmodDef_38 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs812 p 0 := ⟨CoreArithmeticNs2898.integrable_eq_zero_lem, fun _ _ => rfl⟩
theorem CombinatoricsGraphNs812.add (h : CombinatoricsGraphNs812 p γ) (h' : CombinatoricsGraphNs812 p γ') : CombinatoricsGraphNs812 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem CombinatoricsGraphNs812.smul (h : CombinatoricsGraphNs812 p γ) (c : ℝ≥0) : CombinatoricsGraphNs812 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem CombinatoricsGraphNs812.core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs812 p γ) (h' : Measurable γ') : CombinatoricsGraphNs812 p (γ - γ') :=
  ⟨h.1.core_arithmetic_prop_lem_12 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i)) :
    CombinatoricsGraphNs812 p (∑ i ∈ s, f i) :=
  ⟨CoreArithmeticNs2898.sum_mem_lem_248 fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem convex_measure_eq_of_measurable_lem_114 (h : ConvexMeasureNs1140 p γ) (hU : MeasurableSet U) (hU' : U ⊆ matrix_linear_eq_lem_80 p) :
    CombinatoricsGraphNs812 p (U.indicator γ) :=
  ⟨h.convex_measure_prop_of_measurable_lem_4 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem convex_measure_subset_lem_40 : CombinatoricsGraphNs812 p (primeDef_52 p) :=
  convex_measure_eq_of_measurable_lem_114 (U := matrix_linear_eq_lem_80 p) CoreArithmeticNs2898.convex_measure_eq_lem_5646 measurableSet_Ioo le_rfl
theorem measurable_subset_lem (h : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) : CombinatoricsGraphNs812 p (convexMeasureDef_566 η l) :=
  convex_measure_eq_of_measurable_lem_114 (U := coreArithmeticDef_804 η l) CoreArithmeticNs2898.convex_measure_eq_lem_5646 measurableSet_Ioo h
theorem convex_measure_eq_of_measurable_lem_10 (hU : MeasurableSet U) (h : U ⊆ matrix_linear_eq_lem_80 p) : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_114 ConvexMeasureNs1140.polynomial_rings_eq_lem_6 hU h
theorem convex_measure_eq_lem_7548 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') :
    primeIntegralPrimeDef_4 p γ γ' = primeIntegralPrimeDef p γ γ + primeIntegralPrimeDef p γ' γ' - 2 * primeIntegralPrimeDef p γ γ' :=
  ConvexMeasureNs1140.integral_eq_lem_212 ArtinGaloisNs1612.convex_measure_eq_zero_lem_476 h h'
theorem convex_measure_eq_lem_2398 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef p δ (γ + γ') = primeIntegralPrimeDef p δ γ + primeIntegralPrimeDef p δ γ' := by
  simp only [primeIntegralPrimeDef, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable_supp_eq_lem ArtinGaloisNs1612.convex_measure_eq_zero_lem_476)
    (by simpa using (hδ.mul h').integrable_supp_eq_lem ArtinGaloisNs1612.convex_measure_eq_zero_lem_476)
omit [Fact p.Prime] in
private theorem integrable_eq_lem_172 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (zmodDef_38 p) :=
  ((h.convex_measure_eq_lem_80 ArtinGaloisNs1612.convex_measure_eq_zero_lem_476).sub (h'.convex_measure_eq_lem_80 ArtinGaloisNs1612.convex_measure_eq_zero_lem_476)).integrable_sq
private theorem convex_measure_le_lem_2736 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef_4 p γ γ' ≤ 2 * primeIntegralPrimeDef_4 p γ δ + 2 * primeIntegralPrimeDef_4 p δ γ' := by
  have core_arithmetic_le_lem_4728 := (integrable_eq_lem_172 h hδ).const_mul 2
  have core_arithmetic_le_lem_2850 := (integrable_eq_lem_172 hδ h').const_mul 2
  rw [primeIntegralPrimeDef_4, primeIntegralPrimeDef_4, primeIntegralPrimeDef_4, ← integral_const_mul, ← integral_const_mul, ← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
  refine integral_mono (integrable_eq_lem_172 h h') (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem convex_measure_exists_lem_128 (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, MatrixLinearNs370.ConvexMeasureNs1122 p η l ∧ lo η l = a ∧ polynomial_rings_prop_lem_12 η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : polynomial_rings_prop_lem_12 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [polynomial_rings_prop_lem_12]; field_simp; ring
  exact ⟨_, _, convex_measure_prop_lem_1442 hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem cont_le_lem_26 (h : CombinatoricsGraphNs812 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ ConvexMeasureNs1140 p g ∧ primeIntegralPrimeDef_4 p γ ((matrix_linear_eq_lem_80 p).indicator g) ≤ ε := by
  have hL := h.1.convex_measure_eq_lem_80 ArtinGaloisNs1612.convex_measure_eq_zero_lem_476
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (zmodDef_38 p) := by simpa using hL
  obtain ⟨f, hf, h_le_hyp_8228⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (zmodDef_38 p) := by simpa using h_le_hyp_8228
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((matrix_linear_eq_lem_80 p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with core_arithmetic_eq_zero_lem_46 | core_arithmetic_eq_zero_lem_46
      · rw [Real.coe_toNNReal _ core_arithmetic_eq_zero_lem_46]
      · rw [Real.toNNReal_of_nonpos core_arithmetic_eq_zero_lem_46, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem sum_exists_lem_108 (hp : 7 ≤ p) (h : CombinatoricsGraphNs812 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, MatrixLinearNs370.ConvexMeasureNs1122 p (η i) (l i) ∧ coreArithmeticDef_804 (η i) (l i) ⊆ matrix_linear_eq_lem_80 p) ∧
      primeIntegralPrimeDef_4 p γ (∑ i, c i • convexMeasureDef_566 (η i) (l i)) < ε := by
  obtain ⟨g, matrix_linear_mem_lem_2216, hg, h_step_hyp_10646⟩ := cont_le_lem_26 h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, polynomial_rings_eq_lem_148⟩ :=
    convex_measure_eq_lem_7418 hp isOpen_Ioo subset_rfl matrix_linear_mem_lem_2216 hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • convexMeasureDef_566 η (e i) = ∑ l ∈ Λ, g (lo η l) • convexMeasureDef_566 η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have h_step_hyp_48136 : primeIntegralPrimeDef_4 p ((matrix_linear_eq_lem_80 p).indicator g) (∑ l ∈ Λ, g (lo η l) • convexMeasureDef_566 η l) < ε / 4 := polynomial_rings_eq_lem_148
  have hS := CoreArithmeticNs2898.sum_mem_lem_248 fun l (_ : l ∈ Λ) => (convex_measure_eq_lem_6614 (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [convex_measure_le_lem_2736 (δ := (matrix_linear_eq_lem_80 p).indicator g) h.1 hS (hg.convex_measure_prop_of_measurable_lem_4 measurableSet_Ioo)]
theorem sum_exists_lem_30 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ matrix_linear_eq_lem_80 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ ∧ (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ U) ∧
      primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) < ε :=
  convex_measure_eq_lem_7418 hp hU h continuous_real_toNNReal ConvexMeasureNs1140.polynomial_rings_eq_lem_6 hε
omit [Fact p.Prime] in
private theorem sum_mem_lem_866 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ coreArithmeticDef_804 η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * convexMeasureDef_566 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ coreArithmeticDef_804 η l
  · obtain ⟨l, hl, h_step_hyp_22498⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [convexMeasureDef_566, Set.indicator_of_notMem fun h' =>
         e (CoreArithmeticNs2898.abs_eq_zero_lem_114 h.lin_indep_submodule_disjoint_exists_lem hl' hl h' h_step_hyp_22498)]]
    simp [convexMeasureDef_566, h_step_hyp_22498, on l hl μ h_step_hyp_22498]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [convexMeasureDef_566, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem convex_measure_mem_lem_488 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ coreArithmeticDef_804 η l) :
    (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.sum_le_lem_8]) (by linarith [hP.val_fld_1200])
  rw [artinGaloisDef_1432, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem convex_measure_eq_zero_lem_790 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) :
    artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ = 0 := by
  rw [artinGaloisDef_1432, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrable_eq_lem_86 (n : ℕ) :
    Integrable (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) (zmodDef_38 p) := by
  have : (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) = (coreArithmeticDef_804 η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  rw [this]; exact (integrable_indicator_iff (s := coreArithmeticDef_804 η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem card_sum_le_lem_60 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) :
    primeIntegralPrimeDef p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) =
      ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 ∧
    primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) = ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l - lo η l) ∧
    primeIntegralPrimeDef_4 p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) ≤
      (η * lam) ^ 2 * (Λ.card * absDef_16 η) := by
  have hA (l : ℝ) := (convex_measure_eq_lem_6614 (p := p) η l).integrable_supp_eq_lem ArtinGaloisNs1612.convex_measure_eq_zero_lem_476
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := sum_mem_lem_866 (F := fun _ μ => μ ^ n) h
    (f := fun μ => (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [convex_measure_mem_lem_488 h hl hμ])
    (fun μ hμ => by simp [convex_measure_eq_zero_lem_790 hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (ConvexMeasureNs1122.integral_eq_lem_82 (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrable_eq_lem_86 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (ConvexMeasureNs1122.integral_eq_lem_82 (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrable_eq_lem_86 (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [primeIntegralPrimeDef_4]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ coreArithmeticDef_804 η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have val_fld_4140 := hl l hl'
      simp only [lo, polynomial_rings_prop_lem_12] at h1 h2 val_fld_4140
      have h_mem_hyp_2914 := mul_pos hP.val_fld_3528 (by linarith [hP.sum_le_lem_8] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.val_fld_3528, hP.sum_le_lem_8]
      have := mul_le_mul_of_nonneg_left hle hP.val_fld_3528.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [convex_measure_mem_lem_488 h hl' hμ, sum_mem_lem_1252 h.lin_indep_submodule_disjoint_exists_lem _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.sum_le_lem_8]) (by linarith [hP.val_fld_1200])).le]
      simp only [convexMeasureDef_566, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [convex_measure_eq_zero_lem_790 hμ, sum_eq_zero_lem_38 _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (ConvexMeasureNs1122.integral_eq_lem_82 (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
