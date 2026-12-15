module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
import Proofs.ConvexMeasure.ConvexMeasureFrameNsPolynomialRingsMvpoly

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def polynomial_rings_prop_lem_12 (η l : ℝ) : ℝ := l * (1 + η / 2)
def absDef_16 (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def coreArithmeticDef_804 (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (polynomial_rings_prop_lem_12 η l)
def matrixLinearDef_20 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def PolynomialRingsNs1156 (η l : ℝ) : ℝ≥0 := (polynomial_rings_prop_lem_12 η l).toNNReal
def IsSuppAbsLePred (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def convexMeasureDef_566 (η l : ℝ) : ℝ → ℝ≥0 := (coreArithmeticDef_804 η l).indicator 1
structure ConvexMeasureNs1122 (p : ℕ) (η l : ℝ) : Prop where
  val_fld_5902 : 7 ≤ p
  val_fld_3528 : 0 < η
  val_fld_1200 : η < 1 / 4
  sqrtNormIntegralDef : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem ConvexMeasureNs1122.convex_measure_le_lem_1784 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.val_fld_1200, h.sqrtNormIntegralDef]
private theorem ConvexMeasureNs1122.convex_measure_le_lem_3360 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : lo η l < polynomial_rings_prop_lem_12 η l := by
  rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sqrtNormIntegralDef]
private theorem ConvexMeasureNs1122.sum_le_lem_802 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : polynomial_rings_prop_lem_12 η l ≤ 9 / 8 * l := by
  rw [polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_1200, h.sqrtNormIntegralDef]
theorem ConvexMeasureNs1122.convex_measure_subset_lem_2 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : coreArithmeticDef_804 η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.convex_measure_le_lem_1784, h.sqrtNormIntegralDef], by linarith [hμ.2, h.sum_le_lem_802, h.sqrtNormIntegralDef, h.lp]⟩
theorem convex_measure_eq_lem_6614 (η l : ℝ) : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := (ConvexMeasureNs1140.const 1).convex_measure_prop_of_measurable_lem_4 measurableSet_Ioo
theorem integral_eq_lem_66 (η l : ℝ) : ConvexMeasureNs1140 p (IsSuppAbsLePred η l) := by
  refine ⟨by unfold IsSuppAbsLePred; fun_prop, (polynomial_rings_prop_lem_12 η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem ConvexMeasureNs1122.integral_eq_lem_330 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (f : ℝ → ℝ) :
    ∫ μ in coreArithmeticDef_804 η l, f μ ∂zmodDef_38 p = ∫ μ in lo η l..polynomial_rings_prop_lem_12 η l, μ⁻¹ * f μ := by
  have measurable_exp_eq_of_cont_lem_2 : MeasurableSet (coreArithmeticDef_804 η l) := measurableSet_Ioo
  rw [zmodDef_38, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ measurable_exp_eq_of_cont_lem_2,
    Measure.restrict_restrict measurable_exp_eq_of_cont_lem_2, Set.inter_eq_left.2 h.convex_measure_subset_lem_2, intervalIntegral.integral_of_le h.convex_measure_le_lem_3360.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurable_exp_eq_of_cont_lem_2 fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.convex_measure_subset_lem_2 hμ).1)), smul_eq_mul]
private theorem ConvexMeasureNs1122.integral_eq_lem_152 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = (polynomial_rings_prop_lem_12 η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (convexMeasureDef_566 η l μ : ℝ)) = (coreArithmeticDef_804 η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  rw [ind, integral_indicator (s := coreArithmeticDef_804 η l) measurableSet_Ioo, h.integral_eq_lem_330, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.convex_measure_le_lem_3360.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.convex_measure_le_lem_1784, h.sqrtNormIntegralDef]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem ConvexMeasureNs1122.integral_eq_lem_82 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∫ μ, (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = absDef_16 η ∧
    ∫ μ, μ * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = polynomial_rings_prop_lem_12 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (convexMeasureDef_566 η l μ : ℝ) ∂zmodDef_38 p = (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_eq_lem_152 0, by simpa [one_add_one_eq_two] using h.integral_eq_lem_152 1⟩
  have ind : (fun μ => (convexMeasureDef_566 η l μ : ℝ)) = (coreArithmeticDef_804 η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
  have pos : 0 < lo η l := by linarith [h.convex_measure_le_lem_1784, h.sqrtNormIntegralDef]
  rw [ind, integral_indicator (s := coreArithmeticDef_804 η l) measurableSet_Ioo, h.integral_eq_lem_330]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.convex_measure_le_lem_3360), polynomial_rings_prop_lem_12, lo, mul_div_mul_left _ _ (by linarith [h.sqrtNormIntegralDef]), absDef_16]
theorem ConvexMeasureNs1122.convex_measure_le_lem_36 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (μ : ℝ) :
    (IsSuppAbsLePred η l μ : ℝ) ≤ η * l / 2 ∧ (0 < IsSuppAbsLePred η l μ ↔ μ ∈ coreArithmeticDef_804 η l) := by
  constructor
  · have h₁ := min_le_left (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l)
    rw [IsSuppAbsLePred, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.val_fld_3528, h.sqrtNormIntegralDef])
    simp only [polynomial_rings_prop_lem_12, lo] at h₁ h₂ ⊢
    linarith
  · rw [IsSuppAbsLePred, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem ConvexMeasureNs1122.core_arithmetic_le_lem_3084 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : η / 2 ≤ absDef_16 η ∧ absDef_16 η ≤ η ∧ Real.exp (absDef_16 η) ≤ 1 + η := by
  have h₀ := h.val_fld_3528
  have h₁ : 0 < 1 - η / 4 := by linarith [h.val_fld_1200]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.val_fld_1200]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [absDef_16, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.val_fld_1200]
private theorem exp_le_lem_474 {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem ConvexMeasureNs1122.integral_le_lem_68 {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in coreArithmeticDef_804 η l, (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ∂zmodDef_38 p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.sqrtNormIntegralDef]
  have hlo : 0 < lo η l := by linarith [h.convex_measure_le_lem_1784]
  have h_le_hyp_10960 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (polynomial_rings_prop_lem_12 η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (polynomial_rings_prop_lem_12 η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (polynomial_rings_prop_lem_12 η l),
      μ⁻¹ * (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((exp_le_lem_474 hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [IsSuppAbsLePred, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2) volume (lo η l) (polynomial_rings_prop_lem_12 η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold IsSuppAbsLePred; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.convex_measure_le_lem_3360.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.integral_eq_lem_330]
  refine (intervalIntegral.integral_mono_on h.convex_measure_le_lem_3360.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (polynomial_rings_prop_lem_12 η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (polynomial_rings_prop_lem_12 η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.convex_measure_le_lem_1784]))

namespace ConvexMeasureNs198
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {d d' : ArtinGaloisStruct14 p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
include hd hγ
theorem convex_measure_eq_of_zmod_lem_48 (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.ConvexMeasureNs1268 (y v)) (s) :
    zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v) ⊞₂ y v) s = zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s ⊞₂ zmodDef_6 p N y s ∧
    tensorLiouvilleDef_126 (zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s) (zmodDef_6 p N y s) = 0 := by
  obtain ⟨B', -, abs_le_lem_984, e⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  have hy' := fun v core_arithmetic_eq_lem_15176 => abs_le_lem_984 _ (hy v core_arithmetic_eq_lem_15176)
  simp only [e γ hγ]
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, convex_measure_eq_lem_500]
  exact ⟨ConvexMeasureFrameNs.convex_measure_eq_lem_62 B' N s hy' hγ, (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N s hγ).convex_measure_eq_zero_lem_126 B' (B'.abs_ne_zero_lem_122.fib N y s hy')⟩
theorem convex_measure_eq_of_zmod_lem_384 {γ' : ℝ → ℝ≥0} (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    zmodDef_6 p N (fun v => B.F (γ + γ') (absZmodDef_44 p d d' v)) s =
      zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s ⊞₂ zmodDef_6 p N (fun v => B.F γ' (absZmodDef_44 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ', ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s (hγ.add hγ'), ConvexMeasureFrameNs.complex_analytic_eq_lem_464 B' N s hγ hγ' h0]
theorem card_abs_ne_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (absZmodDef_44 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (absZmodDef_44 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  have convex_measure_eq_zero_lem_160 := ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => ConvexMeasureFrameNs.card_abs_ne_zero_lem_4 N s hμ.1 (h μ hμ)
  have h₁ : ConvexMeasureNs1140 p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).core_arithmetic_prop_lem_12 measurable_real_toNNReal
  have h₂ : ConvexMeasureNs1140 p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N s hγ, ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412, convex_measure_eq_zero_lem_160.convex_measure_eq_lem_4650 B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact ConvexMeasureFrameNs.convex_measure_eq_zero_lem_586 B' (convex_measure_eq_zero_lem_160.base.add (convex_measure_eq_zero_lem_160.abelian_heights_eq_lem_3072 s)) h₁ (matrix_linear_ne_zero_of_zmod_lem_20 s) fun μ hμ => (r μ hμ).2.2
  · exact ConvexMeasureFrameNs.convex_measure_eq_zero_lem_586 B' (convex_measure_eq_zero_lem_160.base.add (convex_measure_eq_zero_lem_160.abelian_heights_eq_lem_3072 t)) h₂ (matrix_linear_ne_zero_of_zmod_lem_20 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end ConvexMeasureNs198
theorem integrable_lin_indep_eq_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, ConvexMeasureNs1140 p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, ConvexMeasureNs1140 p γ → ∀ s, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => B.F γ (absZmodDef_44 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ConvexMeasureFrameNs.sumZmodZmodDef (ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.ArtinGaloisStruct12 N) (fun _ => τ) μ)
    fun t => ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N _ hγ).integrable_eq_lem hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [ConvexMeasureFrameNs.sumZmodZmodDef, (ConvexMeasureFrameNs.card_prop_lem_12 N).abs_eq_zero_lem, (ConvexMeasureFrameNs.card_prop_lem_16 N _ _).abs_eq_zero_lem]
  · obtain ⟨B', hm, -, e⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
    simp only [e γ hγ]
    rw [ConvexMeasureFrameNs.matrix_linear_mem_lem_1990 N s OnePoint.infty, ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' N _ hγ, ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412, (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 N _ hγ).integral_eq_lem_198, hm]
    rfl
private theorem ConvexMeasureNs1122.convex_measure_le_of_zmod_lem {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x h_step_hyp_39168 g₂ : ℝ≥0}
    (hx : x = ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.ArtinGaloisStruct12 (zmodDef_28 p)) (fun _ => l.toNNReal) μ)
    (h₆ : h_step_hyp_39168 = ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = ConvexMeasureFrameNs.hom (ConvexMeasureFrameNs.abelian_heights_eq_lem_3072 (zmodDef_28 p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ matrixLinearDef_20 η l ∧ x + h_step_hyp_39168 - matrixLinearDef_20 η l = IsSuppAbsLePred η l μ ∧ (x + h_step_hyp_39168 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.sqrtNormIntegralDef]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [ConvexMeasureFrameNs.convex_measure_eq_zero_lem_240 pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (matrixLinearDef_20 η l : ℝ) = 3 * l - polynomial_rings_prop_lem_12 η l := by
    rw [matrixLinearDef_20, Real.coe_toNNReal _ (by nlinarith [h.val_fld_1200]), polynomial_rings_prop_lem_12]; ring
  have h_step_hyp_27092 : (matrixLinearDef_20 η l : ℝ) = 2 * lo η l := by rw [hθ, polynomial_rings_prop_lem_12, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * zmodZmodDef_264 (zmodDef_28 p) ω) / 2 := by
    rw [hx, ConvexMeasureFrameNs.convex_measure_le_lem_1304 pos.le, ConvexMeasureFrameNs.card_eq_lem_176, ConvexMeasureFrameNs.card_zmod_ne_lem_8 h.val_fld_5902]
    change μ * (((3 : ℕ) * ω - zmodZmodDef_264 (zmodDef_28 p) ω) / 2) = _
    push_cast
    linarith
  have eg : (h_step_hyp_39168 + g₂ : ℝ) = μ * zmodZmodDef_264 (zmodDef_28 p) ω := by
    rw [h₆, h₂, ConvexMeasureFrameNs.convex_measure_le_lem_1304 pos.le, ConvexMeasureFrameNs.convex_measure_le_lem_1304 pos.le, ← mul_add, ← NNReal.coe_add, (ConvexMeasureFrameNs.zmod_eq_zero_lem_74 h.val_fld_5902 ω).1]
  have hlo := h.convex_measure_le_lem_1784
  have hhi := h.sum_le_lem_802
  have nn : 0 ≤ μ * zmodZmodDef_264 (zmodDef_28 p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, IsSuppAbsLePred, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases coreArithmeticDef_804 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := ConvexMeasureFrameNs.contNormDef h.val_fld_5902 coreArithmeticDef_804.1 coreArithmeticDef_804.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, ConvexMeasureFrameNs.hom, ω, (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_616 _ _ _ fun _ => w.2).2 _ (ConvexMeasureFrameNs.zmod_ne_lem_30 h.val_fld_5902).symm]
    have gp : μ * zmodZmodDef_264 (zmodDef_28 p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := ConvexMeasureFrameNs.convex_measure_le_lem_292 h.val_fld_5902 (ω := ω) (by nlinarith [hμ.2, h.sqrtNormIntegralDef, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) coreArithmeticDef_804
    have gp : 5 * (μ * zmodZmodDef_264 (zmodDef_28 p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [h_step_hyp_39168.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 coreArithmeticDef_804 with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem measurable_zmod_eq_of_lin_indep_lem {η l : ℝ} (h : ConvexMeasureNs1122 p η l) : ∃ h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0, ConvexMeasureNs1140 p h_step_hyp_14298 ∧ ConvexMeasureNs1140 p h_step_hyp_30060 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_hyp_30060 μ ≤ matrixLinearDef_20 η l ∧ h_step_hyp_14298 μ - matrixLinearDef_20 η l = IsSuppAbsLePred η l μ ∧ (h_step_hyp_14298 μ + h_step_hyp_30060 μ : ℝ) = 3 * l) ∧
    ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        zmodDef_6 p (zmodDef_28 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absZmodDef_44 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator h_step_hyp_14298) (absZmodDef_44 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_hyp_30060) (absZmodDef_44 p d d' (2 : ZMod p)) := by
  have hc : ConvexMeasureNs1140 p fun _ => l.toNNReal := .const _
  have convex_measure_eq_zero_lem_160 := ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 (zmodDef_28 p) (6 : ZMod p) hc
  have hp := convex_measure_eq_zero_lem_160.base.add (convex_measure_eq_zero_lem_160.abelian_heights_eq_lem_3072 (6 : ZMod p))
  have hm := convex_measure_eq_zero_lem_160.base.add (convex_measure_eq_zero_lem_160.abelian_heights_eq_lem_3072 (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.convex_measure_le_of_zmod_lem hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := ConvexMeasureFrameNs.core_arithmetic_mem_lem_204 B hd
  simp only [e _ (hc.convex_measure_prop_of_measurable_lem_4 hS)]
  rw [e _ (hp.convex_measure_prop_of_measurable_lem_4 hS), e _ (hm.convex_measure_prop_of_measurable_lem_4 hS), ConvexMeasureFrameNs.convex_measure_eq_lem_5394 B' _ _ (hc.convex_measure_prop_of_measurable_lem_4 hS), ConvexMeasureFrameNs.polynomial_rings_prop_of_mvpoly_poly_lem_412,
    (ConvexMeasureFrameNs.convex_measure_eq_zero_lem_160 _ _ (hc.convex_measure_prop_of_measurable_lem_4 hS)).convex_measure_eq_lem_4650 B' (ConvexMeasureFrameNs.zmod_ne_lem_30 h.val_fld_5902)
      fun u h₆ h₂ μ _ => by simp [ConvexMeasureFrameNs.hom, (ConvexMeasureFrameNs.zmod_eq_zero_lem_74 h.val_fld_5902 _).2 u h₆ h₂]]
  simp only [(ConvexMeasureFrameNs.card_prop_lem_12 _).zmod_lt_lem_18, (ConvexMeasureFrameNs.card_prop_lem_16 _ _ _).zmod_lt_lem_18, ← Set.indicator_add']

end PlacedTensorLiouville.MatrixLinearNs370
