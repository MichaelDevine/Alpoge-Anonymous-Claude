import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2
import Proofs.ConvexMeasure.CoreArithmeticNs4020ZmodExistsMeasurablePart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282
import Proofs.ConvexMeasure.ConvexMeasureNs878ZmodNe10

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CombinatoricsGraphNs88

theorem combinatorics_graph_le_lem_3046 {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ coreArithmeticDef_804 η' l) :
    l ≤ ρ * (IsSuppAbsLePred η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (polynomial_rings_prop_lem_12 η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, polynomial_rings_prop_lem_12] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [IsSuppAbsLePred, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]

theorem abs_le_lem_2132 {m n : ℕ} {x : ConvexMeasureNs1340 W m} (hx : ConvexMeasureStruct116 x) (hle : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) {E : towerBound → ZMod (p ^ m)}
    (hE : MatrixLinearNs1134 E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : norm_integral_eq_of_measurable_lem (x E) ≤ t := by
  refine (log_card_le_lem_262 hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end CombinatoricsGraphNs88
open CombinatoricsGraphNs88

theorem combinatorics_graph_eq_lem_5150 : CombinatoricsGraphNs88 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη val_fld_128 hρ he hj
  have hp := hN.computable_eq_lem_80
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((coreArithmeticDef_804 η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul val_fld_128 hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ coreArithmeticDef_804 η' l <;> simp [convexMeasureDef_566, hμ]
  obtain ⟨q, hq, h_eq_hyp_4572⟩ := zmod_exists_of_measurable_lem_2 (S := coreArithmeticDef_804 η' l) O val_fld_128 hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((coreArithmeticDef_804 η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h_eq_hyp_4572
  have h_le_hyp_10960 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.artinGaloisDef_934.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono val_fld_128 hG (hq.smul val_fld_128 hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.val_fld_3528
      have hi₀ : 0 ≤ polynomial_rings_prop_lem_12 η l := by rw [polynomial_rings_prop_lem_12]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, PolynomialRingsNs1156, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ polynomial_rings_prop_lem_12 η l := by rw [polynomial_rings_prop_lem_12]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ coreArithmeticDef_804 η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact combinatorics_graph_le_lem_3046 l.2 h_le_hyp_10960 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.zmod_lt_lem_36 val_fld_128 j.le_succ
  have hl := O.matrix_linear_le_lem_282 val_fld_128 hG l
  have hy := O.matrix_linear_le_lem_282 val_fld_128 hG (convexMeasureDef_912 η l)
  refine ⟨q, ⟨⟨hG'.convex_measure_eq_lem_1910, hG.convex_measure_eq_lem_1910, hq.convex_measure_eq_lem_1910⟩, ⟨by simpa using hG'.le, hG.abs_eq_lem_1510 val_fld_128, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, h_eq_hyp_8626, -⟩ := convex_measure_iff_lem_102.1 hA
  have shift : CoreArithmeticNs2200.CombinatoricsGraphNs282 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift val_fld_128 hG le_rfl hL
  have h_step_hyp_13924 : CoreArithmeticNs2200.CombinatoricsGraphNs282 q (fun E => convexMeasureDef_912 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift val_fld_128 hG le_rfl hL
  have label : ∀ v, convexMeasureDef_462 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 v)) = l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.core_arithmetic_eq_of_zmod_lem_110 hA _
  have complex_analytic_ne_zero_lem_6 : CoreArithmeticNs2200.coreArithmeticDef_22 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [CoreArithmeticNs2200.coreArithmeticDef_22]
  have hu := CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 label 6
  have ext := (CoreArithmeticNs2200.inj_eq_lem_146 (CoreArithmeticNs2200.inj_zmod_lt_lem hp)).extend_apply c fun _ => 0
  have add : IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ))
      (fun v => (l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v =>
          l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) c 6 := by
    rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v),
        CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 ext]
    refine (hx.convex_measure_eq_of_zmod_lem_328 val_fld_128 hG hA _ hi _ (fun v core_arithmetic_eq_lem_15176 => ?_) _).trans
        (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, CoreArithmeticNs2200.coreArithmeticDef_22 p (convexMeasureDef_106 i) = v := by simpa [CoreArithmeticNs2200.convexMeasureDef_14] using core_arithmetic_eq_lem_15176
    exact (ext i).symm ▸ hc i
  set U := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ))
    (fun v => l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h_step_hyp_41994 : core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) U = q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ convexMeasureDef_912 η l • (L.G j).up (j + 1) A₂ := by
    have core_arithmetic_eq_lem_23628 : core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) (zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        convexMeasureDef_462 q (fun E => convexMeasureDef_912 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) :=
                h_eq_hyp_4572 A₁ A₂ hA
    rw [← complex_analytic_ne_zero_lem_6, ← CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, ← hu, h_step_hyp_13924.core_arithmetic_eq_of_zmod_lem_110 hA] at core_arithmetic_eq_lem_23628
    exact core_arithmetic_eq_lem_23628
  obtain ⟨h_step_hyp_62058, -, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)
  have euclid_norm_eq_lem_8 : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) U) := h_step_hyp_41994 ▸
    (convex_measure_eq_lem_350 iL (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_62058) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_62058) (hy.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_eq_hyp_8626)).2 (hy.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_eq_hyp_8626)
  have wittSubspaceDef_592 : ConvexMeasureConeNs14 U := by
    have := (hx.convex_measure_eq_of_card_lem_6 val_fld_128 hG hA (zmodDef_28 p) (ConvexMeasureNs878.card_zmod_ne_lem_8 val_fld_128).ge
        (ConvexMeasureNs878.zmod_ne_zero_lem_44 val_fld_128)).2 0
    rw [hu, CoreArithmeticNs2200.combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6]
    simpa using this
  have combinatorics_graph_mem_lem_228 : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ A₂)
      (l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => convex_measure_eq_lem_178 ((hx.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA _)).1).mono
      (convex_measure_eq_lem_2946 (ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _) (ConvexMeasureNs506.inj_eq_lem_156 _ _) _))
      ((hl.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_eq_hyp_8626).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _))
  have box := convex_measure_le_lem_2700 hA hi (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) combinatorics_graph_mem_lem_228 6) (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hc 6) (convexMeasureDef_858 η l) wittSubspaceDef_592 euclid_norm_eq_lem_8
  dsimp only [IsConvexMeasureLePred26]
  rw [add, ← h_step_hyp_41994]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (convex_measure_eq_zero_lem_728 _))
  have lt : ∀ v : Fin 3, norm_integral_eq_of_measurable_lem (l • L.G (j + 1) (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤
      2 * l * t := by
    intro v
    have a := abs_le_lem_2132 hG'.convex_measure_eq_lem_1910 (by simpa using hG'.le)
        (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))).1 hj ht hN.artinGaloisDef_934.1
    have b := abs_le_lem_2132 up.1 up.2.2.1 h_eq_hyp_8626 hj ht hN.artinGaloisDef_934.1
    refine (convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
    nlinarith [l.2]
  have h_le_hyp_3820 : norm_integral_eq_of_measurable_lem U ≤ 6 * l * t := by
    refine (sum_le_lem_174 p (inj_zmod_mem_lem hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (mvpoly_poly_eq_lem_28 A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 :=
        (mul_le_mul_of_nonneg_right hj' lp).trans hN.artinGaloisDef_934.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  have hθ : (convexMeasureDef_858 η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have h_sqrt_eq_hyp_2 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
