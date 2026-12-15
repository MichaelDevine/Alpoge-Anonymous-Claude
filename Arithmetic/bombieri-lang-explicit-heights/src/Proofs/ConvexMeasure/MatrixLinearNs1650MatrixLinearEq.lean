module
public import Proofs.CoreArithmetic.CoreArithmeticNs2898GeneralPosition
import Proofs.ConvexMeasure.ArtinGaloisNs1612ConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableLt8

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370 ArtinGaloisNs1612

def matrix_linear_eq_lem_80 (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def CombinatoricsGraphNs812 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := ConvexMeasureNs1140 p γ ∧ ∀ μ ∉ matrix_linear_eq_lem_80 p, γ μ = 0
def artinGaloisDef_1432 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def primeDef_52 (p : ℕ) : ℝ → ℝ≥0 := (matrix_linear_eq_lem_80 p).indicator 1
def primeIntegralPrimeDef (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p
def primeIntegralPrimeDef_2 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂zmodDef_38 p
def primeIntegralPrimeDef_4 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂zmodDef_38 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs812 p 0 := ⟨CoreArithmeticNs2898.integrable_eq_zero_lem, fun _ _ => rfl⟩
theorem CombinatoricsGraphNs812.add (h : CombinatoricsGraphNs812 p γ) (h' : CombinatoricsGraphNs812 p γ') : CombinatoricsGraphNs812 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem CombinatoricsGraphNs812.smul (h : CombinatoricsGraphNs812 p γ) (c : ℝ≥0) : CombinatoricsGraphNs812 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem CombinatoricsGraphNs812.core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs812 p γ) (h' : Measurable γ') : CombinatoricsGraphNs812 p (γ - γ') :=
  ⟨h.1.core_arithmetic_prop_lem_12 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i)) : CombinatoricsGraphNs812 p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => CombinatoricsGraphNs812.add) CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 h
private theorem convex_measure_eq_of_measurable_lem_114 (h : ConvexMeasureNs1140 p γ) (hU : MeasurableSet U) (hU' : U ⊆ matrix_linear_eq_lem_80 p) : CombinatoricsGraphNs812 p (U.indicator γ) :=
  ⟨h.convex_measure_prop_of_measurable_lem_4 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem convex_measure_subset_lem_40 : CombinatoricsGraphNs812 p (primeDef_52 p) := convex_measure_eq_of_measurable_lem_114 CoreArithmeticNs2898.convex_measure_eq_lem_5646 measurableSet_Ioo le_rfl
theorem measurable_subset_lem (h : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) : CombinatoricsGraphNs812 p (convexMeasureDef_566 η l) := convex_measure_eq_of_measurable_lem_114 CoreArithmeticNs2898.convex_measure_eq_lem_5646 measurableSet_Ioo h
theorem convex_measure_eq_of_measurable_lem_10 (hU : MeasurableSet U) (h : U ⊆ matrix_linear_eq_lem_80 p) : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_114 ConvexMeasureNs1140.polynomial_rings_eq_lem_6 hU h
theorem convex_measure_eq_lem_7548 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : primeIntegralPrimeDef_4 p γ γ' = primeIntegralPrimeDef p γ γ + primeIntegralPrimeDef p γ' γ' - 2 * primeIntegralPrimeDef p γ γ' :=
  h.integral_eq_lem_212 convex_measure_eq_zero_lem_476 h'
theorem convex_measure_eq_lem_2398 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef p δ (γ + γ') = primeIntegralPrimeDef p δ γ + primeIntegralPrimeDef p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable_supp_eq_lem convex_measure_eq_zero_lem_476) ((hδ.mul h').integrable_supp_eq_lem convex_measure_eq_zero_lem_476))
  simp only [primeIntegralPrimeDef, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_eq_lem_172 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (zmodDef_38 p) :=
  ((h.convex_measure_eq_lem_80 convex_measure_eq_zero_lem_476).sub (h'.convex_measure_eq_lem_80 convex_measure_eq_zero_lem_476)).integrable_sq
private theorem convex_measure_le_lem_2736 (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef_4 p γ γ' ≤ 2 * primeIntegralPrimeDef_4 p γ δ + 2 * primeIntegralPrimeDef_4 p δ γ' := by
  have i₁ := (integrable_eq_lem_172 h hδ).const_mul 2
  have i₂ := (integrable_eq_lem_172 hδ h').const_mul 2
  rw [primeIntegralPrimeDef_4, primeIntegralPrimeDef_4, primeIntegralPrimeDef_4, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_eq_lem_172 h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem convex_measure_exists_lem_128 (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, MatrixLinearNs370.ConvexMeasureNs1122 p η l ∧ lo η l = a ∧ polynomial_rings_prop_lem_12 η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have h_step_hyp_42744 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have h_step_hyp_34268 : polynomial_rings_prop_lem_12 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [polynomial_rings_prop_lem_12]
    field_simp
    ring
  refine ⟨_, _, convex_measure_prop_lem_1442 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨h_step_hyp_42744.symm ▸ ha, h_step_hyp_34268.symm ▸ hb⟩, h_step_hyp_42744, h_step_hyp_34268⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem cont_le_lem_26 (h : CombinatoricsGraphNs812 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ ConvexMeasureNs1140 p g ∧ primeIntegralPrimeDef_4 p γ ((matrix_linear_eq_lem_80 p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.convex_measure_eq_lem_80 (convex_measure_eq_zero_lem_476 (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, convex_measure_ne_zero_lem_166, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_eq_lem_172 h.1 (convex_measure_ne_zero_lem_166.convex_measure_prop_of_measurable_lem_4 measurableSet_Ioo))
    ((h.1.convex_measure_eq_lem_80 convex_measure_eq_zero_lem_476).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem sum_exists_lem_108 (hp : 7 ≤ p) (h : CombinatoricsGraphNs812 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, MatrixLinearNs370.ConvexMeasureNs1122 p (η i) (l i) ∧ coreArithmeticDef_804 (η i) (l i) ⊆ matrix_linear_eq_lem_80 p) ∧
      primeIntegralPrimeDef_4 p γ (∑ i, c i • convexMeasureDef_566 (η i) (l i)) < ε := by
  obtain ⟨g, cont, convex_measure_ne_zero_lem_166, close⟩ := cont_le_lem_26 h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, prodDef_102, sub, close'⟩ :=
    convex_measure_eq_lem_7418 (U := matrix_linear_eq_lem_80 p) hp isOpen_Ioo le_rfl cont convex_measure_ne_zero_lem_166 (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨prodDef_102.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • convexMeasureDef_566 η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • convexMeasureDef_566 η l]
  have := convex_measure_le_lem_2736 h.1 (CoreArithmeticNs2898.sum_mem_lem_248 (s := Λ) fun l _ => (convex_measure_eq_lem_6614 η l).smul (g (lo η l)))
    (convex_measure_ne_zero_lem_166.convex_measure_prop_of_measurable_lem_4 (I := matrix_linear_eq_lem_80 p) measurableSet_Ioo)
  change primeIntegralPrimeDef_4 p _ _ < _ at close'
  linarith

theorem sum_exists_lem_30 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ matrix_linear_eq_lem_80 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ ∧ (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ U) ∧
      primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) < ε :=
  convex_measure_eq_lem_7418 hp hU h continuous_real_toNNReal ConvexMeasureNs1140.polynomial_rings_eq_lem_6 hε

omit [Fact p.Prime] in
private theorem sum_mem_lem_866 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ coreArithmeticDef_804 η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * convexMeasureDef_566 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ coreArithmeticDef_804 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [convexMeasureDef_566, Set.indicator_of_notMem fun hμ' => e (CoreArithmeticNs2898.abs_eq_zero_lem_114 h.lin_indep_submodule_disjoint_exists_lem hl' hl hμ' hμ)]]
    simp [convexMeasureDef_566, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [convexMeasureDef_566, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem convex_measure_mem_lem_488 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ coreArithmeticDef_804 η l) :
    (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ : ℝ) = μ := by
  rw [artinGaloisDef_1432, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).convex_measure_subset_lem_2 hμ).1)]
private theorem convex_measure_eq_zero_lem_790 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) :
    artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_eq_lem_86 (n : ℕ) : Integrable (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) (zmodDef_38 p) := by
  have : (fun μ => μ ^ n * (convexMeasureDef_566 η l μ : ℝ)) = (coreArithmeticDef_804 η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  rw [this, coreArithmeticDef_804, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem card_sum_le_lem_60 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) :
    primeIntegralPrimeDef p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) = ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 ∧
    primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) = ∑ l ∈ Λ, (polynomial_rings_prop_lem_12 η l - lo η l) ∧
    primeIntegralPrimeDef_4 p (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) ≤ (η * lam) ^ 2 * (Λ.card * absDef_16 η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := sum_mem_lem_866 h (f := fun μ => artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ * artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [convex_measure_mem_lem_488 h hl hμ, sq]) fun μ hμ => by
        simp [convex_measure_eq_zero_lem_790 hμ]
    rw [primeIntegralPrimeDef, funext parts, integral_finsetSum _ fun l _ => integrable_eq_lem_86 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_eq_lem_82.2.2
  · have parts := sum_mem_lem_866 h (f := fun μ => artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => convex_measure_mem_lem_488 h hl hμ) fun μ hμ => by simp [convex_measure_eq_zero_lem_790 hμ]
    rw [primeIntegralPrimeDef_2, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_eq_lem_86 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_eq_lem_82.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (convexMeasureDef_566 η l μ : ℝ)) (zmodDef_38 p) := fun l _ =>
      ((convex_measure_eq_lem_6614 η l).integrable_supp_eq_lem convex_measure_eq_zero_lem_476).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = (η * lam) ^ 2 * (Λ.card * absDef_16 η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).integral_eq_lem_82.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := sum_mem_lem_866 h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (artinGaloisDef_1432 (⋃ l ∈ Λ, coreArithmeticDef_804 η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • convexMeasureDef_566 η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [convex_measure_mem_lem_488 h hl hμ, sum_mem_lem_1252 h.lin_indep_submodule_disjoint_exists_lem (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [convex_measure_eq_zero_lem_790 hμ, sum_eq_zero_lem_38 (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · obtain ⟨-, val_fld_3528, val_fld_1200, sqrtNormIntegralDef, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [polynomial_rings_prop_lem_12] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) val_fld_3528.le
        nlinarith
    · simp [convexMeasureDef_566, hμ]

end PlacedTensorLiouville.MatrixLinearNs1650
