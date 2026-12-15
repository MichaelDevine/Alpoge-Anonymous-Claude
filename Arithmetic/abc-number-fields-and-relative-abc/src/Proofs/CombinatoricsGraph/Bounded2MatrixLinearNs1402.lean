import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.ConvexMeasureOrderNs4OrderSumLe1474
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.ConvexMeasure.HeightsMeasurableEq70

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086)

namespace ConvexMeasureNs2000

structure MatrixLinearNs1402 (A : ConvexMeasureReductionNs) (n : ℕ) where
  V : Type
  R : Type
  val_fld_646 : Fintype V
  val_fld_830 : DecidableEq V
  val_fld_140 : Fintype R
  val_fld_5606 : DecidableEq R
  Z : V → convexMeasureDef_52
  z : V → ℝ
  w : R → V → A.CoreArithmeticNs16
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] MatrixLinearNs1402.val_fld_646 MatrixLinearNs1402.val_fld_830 MatrixLinearNs1402.val_fld_140 MatrixLinearNs1402.val_fld_5606

variable {A : ConvexMeasureReductionNs} {n : ℕ}

def IsCoreArithmeticEqPred168 (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) (p : SchemesCurvesNs400 × (s.V → convexMeasureDef_52)) : Prop :=
  ConvexMeasureNs2086 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.CoreArithmeticNs3162 (Sum.elim s.Z p.2) (absDef_190 s.w s.w) (absDef_178 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    tac_step_4 K.S (absDef_178 s.a s.a) 0 = √2 * tac_step_4 K.S s.a 0

open Classical in
def IsCoreArithmeticExistsPred22 (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) : SchemesCurvesNs400 × (s.V → convexMeasureDef_52) :=
  if h : ∃ p, IsCoreArithmeticEqPred168 K s p then h.choose else (1, s.Z)

theorem core_arithmetic_prop_lem_3106 {K : CoreArithmeticNs104 A n} {s : MatrixLinearNs1402 A n} (h : ∃ p, IsCoreArithmeticEqPred168 K s p) :
    IsCoreArithmeticEqPred168 K s (IsCoreArithmeticExistsPred22 K s) := by
  unfold IsCoreArithmeticExistsPred22
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) : MatrixLinearNs1402 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  val_fld_646 := inferInstance
  val_fld_830 := inferInstance
  val_fld_140 := inferInstance
  val_fld_5606 := inferInstance
  Z := Sum.elim s.Z (IsCoreArithmeticExistsPred22 K s).2
  z := Sum.elim s.z s.z
  w := absDef_190 s.w s.w
  a := absDef_178 s.a s.a
  y := s.y ⊞₂ (IsCoreArithmeticExistsPred22 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def log_exp_le_of_norm_lem_12 (K : CoreArithmeticNs104 A n) (s₀ : MatrixLinearNs1402 A n) : ℕ → MatrixLinearNs1402 A n
  | 0 => s₀
  | l + 1 => next K (log_exp_le_of_norm_lem_12 K s₀ l)

structure CardStruct102 (K : CoreArithmeticNs104 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MatrixLinearNs1402 A n) : Prop where
  val_fld_160 : ConvexMeasureNs2086 s.Z s.z 0
  size : ∀ α, K.val_fld_6270 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.CoreArithmeticNs3162 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.coreArithmeticDef_1504 60 + 1)
  card_le_of_mvpoly_poly_lem_20 : s.c + 1 = 2 ^ (l + 1)
  gram : tac_step_4 K.S s.a 0 = √2 ^ l * g

theorem core_arithmetic_le_lem_770 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem core_arithmetic_prop_lem_3636 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MatrixLinearNs1402 A n} (hl : l < K.j₀) (I : CardStruct102 K N g l s) :
    CardStruct102 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := core_arithmetic_le_lem_770 hK hl
    have h₂ := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.card_le_of_mvpoly_poly_lem_20]
  obtain ⟨g', Z', h_step_hyp_41566, hrep, h_step_hyp_9926⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.val_fld_160 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := core_arithmetic_prop_lem_3106 ⟨(g', Z'), h_step_hyp_41566, hrep, h_step_hyp_9926⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.coreArithmeticDef_1504 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.card_le_of_mvpoly_poly_lem_20]
  · change tac_step_4 K.S (absDef_178 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem core_arithmetic_prop_of_abs_lem_2 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {N : ℕ} {g : ℝ} {s₀ : MatrixLinearNs1402 A n}
    (h₀ : CardStruct102 K N g 0 s₀) : ∀ l ≤ K.j₀, CardStruct102 K N g l (log_exp_le_of_norm_lem_12 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => core_arithmetic_prop_lem_3636 hK hD hl (core_arithmetic_prop_of_abs_lem_2 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem core_arithmetic_le_lem_2854 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hM : CoreArithmeticNs1654) (hB : CoreArithmeticNs1594) (hR : IsAbsEqZeroPred4)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MatrixLinearNs1402 A n} (hl : l ≤ K.j₀)
    (I : CardStruct102 K N g l s) :
    K.ConvexMeasureNs408 (K.Q ^ 43) s.y ∧ norm_integral_eq_of_measurable_lem s.y.matrix_linear_eq_lem_3254 ≤ √2 ^ l * g + 2 ^ l * (2 * K.coreArithmeticDef_1504 60) := by
  have h₄ := core_arithmetic_le_lem_770 hK hl
  have h_step_hyp_11176 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 43) (by norm_num)
  have h_eq_hyp_7978 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 59) (by norm_num)
  have h_eq_hyp_2294 := hK.core_arithmetic_le_lem_4868 (i := 57) (j := 60) (by norm_num)
  have h_step_hyp_51620 := I.card_le_of_mvpoly_poly_lem_20
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have sumDef_588 := ((hB K hK).1 s.Z s.z 10 I.val_fld_160 I.size hcard (by norm_num)).1
  have h_step_hyp_16176 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c sumDef_588 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have matrix_linear_eq_lem_4016 := hK.core_arithmetic_le_lem_5704 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_4016 h2
  have h_sum_hyp_8 := I.err
  rw [I.gram] at h_step_hyp_16176
  linarith [(abs_sub_le_iff.1 h_step_hyp_16176).1]

end ConvexMeasureNs2000

open ConvexMeasureNs2000 in
theorem core_arithmetic_eq_lem_8296 : ConvexMeasureConeNs28 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_step_hyp_41566 hsize hcard hrep
  let s₀ : MatrixLinearNs1402 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.coreArithmeticDef_1504 60, 1⟩
  have h₀ : CardStruct102 K (K.Q ^ 15 * 2 ^ K.r) (tac_step_4 K.S a 0) 0 s₀ :=
    ⟨h_step_hyp_41566, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (log_exp_le_of_norm_lem_12 K s₀ l).y, fun l => (IsCoreArithmeticExistsPred22 K (log_exp_le_of_norm_lem_12 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact core_arithmetic_le_lem_2854 hK hM hB hR le_rfl hl (core_arithmetic_prop_of_abs_lem_2 hK hD h₀ l hl)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville CoreArithmeticNs3666

private theorem core_arithmetic_le_lem_784 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_3146 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (linear_recurrence_eq_lem_476 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (matrix_linear_eq_lem_4296 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have matrix_linear_exists_of_surj_lem : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs linear_recurrence_eq_lem_476
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have polynomial_rings_lt_lem_158 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg linear_recurrence_eq_lem_476 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have polynomial_rings_eq_lem_5740 : k * e ≤ k := mul_le_of_le_one_right linear_recurrence_eq_lem_476 e1
  have matrix_linear_eq_lem_6442 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_hyp_8316 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem log_le_lem_796 : IsCoreArithmeticEqPred1882 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp matrix_eq_zero_lem_168 hδ hdist hb hX hY
  show (k : ℝ) * A.MatrixLinearNs1182 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + k))
  have hX' : -A.logPrimeDef_12 q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X := hX
  have hY' : A.logPrimeDef_12 q Λ x ≤ Y := hY
  have h_log_le_hyp_648 : Real.log q * dist p Λ ≤ J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ) := hdist
  have hb' : Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b x Λ + J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 - δ * J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤
      Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b x p := by
    rw [← convex_measure_eq_zero_lem_266]; exact hb
  have hI : A.ConvexMeasureReductionNs2 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) := (ConvexMeasureReductionNs.ConvexMeasureReductionNs2.propIndicator hT).smul _
  have hIR : ConvexMeasureNs2026.ConvexMeasureNs836 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) R :=
    ((Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 T).smul k).mono (by simpa using hk)
  have hind : A.logPrimeDef_12 q p ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) = -((k : ℝ) * A.MatrixLinearNs1182 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have prod_prop_lem : A.logPrimeDef_12 q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤
      A.logPrimeDef_12 q p x + A.logPrimeDef_12 q p ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) R hp hR hx hI hxR hIR
  have hlip : |A.logPrimeDef_12 q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) - A.logPrimeDef_12 q Λ (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T)| ≤
      Real.log q * (norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 * dist p Λ) :=
    (hB.IsSumZmodLePred8 q p Λ hp hΛ).2.1 _
  have h_eq_hyp_7488 := (abs_le.1 hlip).1
  have hxp : A.logPrimeDef_12 q p x = A.logPrimeDef_12 q Λ x + Real.log q * ((A.mvpoly_poly_coeff_ne_zero_lem q).b x Λ - (A.mvpoly_poly_coeff_ne_zero_lem q).b x p) := by
    unfold ConvexMeasureReductionNs.logPrimeDef_12; ring
  have e1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
    have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
    have computable_exists_lem_38 := (Heights.ConvexMeasureOrderNs4.convex_measure_iff_lem_88 (M := A.M) T).computable_exists_lem_38.abs_le_lem_2132
        (Nat.cast_nonneg _) hm.le
    exact (FilteredRingGrading.matrix_linear_le_lem_668 hm _).trans (by simpa using computable_exists_lem_38)
  have hV : (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ (k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 := by
    rw [← core_arithmetic_le_lem_784, FilteredRingGrading.abs_eq_lem_792]
  have matrix_linear_eq_lem_4296 : norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ^ 2 =
      norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ^ 2 + (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ^ 2 + 2 *
              ((k : ℝ) * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254) := by
    rw [hV, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x.matrix_linear_eq_lem_3254, NNReal.coe_natCast, mul_pow]
  have hcs : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 :=
    (le_abs_self _).trans ((abs_le_lem_606 _ _).trans_eq (mul_comm _ _))
  set a := norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254
  set v := norm_integral_eq_of_measurable_lem (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254
  set e := norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254
  set s := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
  have a0 : 0 ≤ a := convex_measure_eq_zero_lem_728 _
  have v0 : 0 ≤ v := convex_measure_eq_zero_lem_728 _
  have e0 : 0 ≤ e := convex_measure_eq_zero_lem_728 _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := core_arithmetic_le_lem_3146 a0 v0 e0 e1 linear_recurrence_eq_lem_476 hδ matrix_linear_eq_lem_4296 (by rw [mul_comm]; exact hcs)
  have h_eq_hyp_5692 := mul_le_mul_of_nonneg_left key matrix_eq_zero_lem_168
  have h_step_hyp_42908 := mul_le_mul_of_nonneg_left h_log_le_hyp_648 v0
  have h_le_hyp_15230 : A.logPrimeDef_12 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_step_hyp_33630 : -A.logPrimeDef_12 q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_le_hyp_4844 : (k : ℝ) * A.MatrixLinearNs1182 q p T ≤
      A.logPrimeDef_12 q p x - A.logPrimeDef_12 q p (x ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_eq_lem_12132 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (T : A.M.Sub Unit) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator T) = FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g T) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_2926]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> simp [ConvexMeasureReductionNs.convexMeasureDef_344]

private theorem core_arithmetic_eq_lem_17236 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (y : A.M.F) :
    A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 = (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 := by
  show A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) =
    (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem)
  rw [A.toConvexMeasureNs210.convex_measure_eq_lem_1200, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]

private theorem core_arithmetic_eq_lem_24770 {A : ConvexMeasureReductionNs} (g : SchemesCurvesNs400) (S : A.M.Sub Unit) : A.convexMeasureDef_344 g (A.convexMeasureDef_344 g⁻¹ S) = S := by
  simp only [ConvexMeasureReductionNs.convexMeasureDef_344]
  rw [← A.arithmeticAction.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticAction.one]

theorem core_arithmetic_eq_lem_14504 : IsCoreArithmeticEqPred2396 := by
  intro A C J c combinatoricsGraphDef_120 eL eg q Λ p g x x' S K absDef_436 hS hK hp matrix_eq_zero_lem_168 hc hx' hU hL hg
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have val_fld_6544 : A.convexMeasureDef_344 g (A.convexMeasureDef_344 g⁻¹ S) = S := core_arithmetic_eq_lem_24770 g S
  have h_step_hyp_35412 : A.ConvexMeasureNs104 (A.convexMeasureDef_344 g⁻¹ S) := hS.arithmeticAction g⁻¹
  have matrix_linear_lt_lem_352 := (absDef_436.matrix_linear_le_of_matrix_lem_70 q p S K hS hK).2
  have h_eq_hyp_2416 := hU (S ⊔ K) (Or.inl rfl)
  have h_eq_hyp_8830 := hU (S ⊓ K) (Or.inr rfl)
  have h_step_hyp_62784 := hL K
  have h_eq_hyp_9220 := hL (A.convexMeasureDef_344 g⁻¹ S)
  have h_eq_hyp_4148 := (absDef_436.inv q g p).1 _ h_step_hyp_35412
  have h_eq_hyp_1142 := (absDef_436.inv q g Λ).1 _ h_step_hyp_35412
  rw [val_fld_6544] at h_eq_hyp_4148 h_eq_hyp_1142
  have hgp : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 (g • p) = 0 := by rw [(A.witt_subspace_eq_lem_2598 q g p).1]; exact hp
  have t2 := (absDef_436.IsSumZmodLePred8 q (g • p) p hgp hp).1 S
  have h_eq_hyp_7284 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) x - val T * x.integrable_integral_eq_of_tendsto_lem :=
      fun T => by
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, FilteredRingGrading.convex_measure_eq_lem_3758]
  have h_step_hyp_33734 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (g • x) - val S * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← A.toConvexMeasureNs210.convex_measure_eq_lem_6266 g, core_arithmetic_eq_lem_17236, core_arithmetic_eq_lem_17236, core_arithmetic_eq_lem_12132, val_fld_6544, FilteredRingGrading.convex_measure_eq_lem_3122 hm,
        FilteredRingGrading.convex_measure_eq_lem_3758,
      A.toConvexMeasureNs210.convex_measure_eq_lem_6816]
    rfl
  have artin_galois_eq_of_mvpoly_poly_lem_238 := FilteredRingGrading.convex_measure_le_lem_2190 (le_sup_right : K ≤ S ⊔ K) hc
  have card_mem_lem_36 := FilteredRingGrading.convex_measure_le_lem_3450 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x' x
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator (S ⊓ K)) x x'
  have convexMeasureDef_106 := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator S) x (g • x)
  have mvpoly_poly_eq_lem_1986 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm S
  have polynomial_rings_eq_lem_4406 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_1518 hm (S ⊓ K)
  have d1 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have d2 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg polynomial_rings_eq_lem_4406
  have d3 : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg mvpoly_poly_eq_lem_1986
  have absDef_164 : val (S ⊔ K) * x.integrable_integral_eq_of_tendsto_lem + val (S ⊓ K) * x.integrable_integral_eq_of_tendsto_lem = val S * x.integrable_integral_eq_of_tendsto_lem + val K * x.integrable_integral_eq_of_tendsto_lem := by
    rw [← add_mul, ← add_mul, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30]
  have hrel := ConvexMeasureNs2062.convex_measure_eq_zero_lem_872 S K
  have hB : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊔ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊓ K)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126
      (FilteredRingGrading.propIndicator K).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.convexMeasureDef_344 g⁻¹ S)).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 ≤
               c * ConvexMeasureNs2062.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_step_hyp_33734, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB matrix_eq_zero_lem_168
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 CoreArithmeticNs822)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

private theorem combinatorics_graph_le_lem_824 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.val_fld_6270 ≤ z α) (l : σ × K.C) : K.val_fld_6270 ≤ K.IsMatrixLinearLePred z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardDef_2 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem core_arithmetic_eq_lem_22966 : IsCoreArithmeticEqPred106 := by
  intro val_fld_5784 val_fld_6108 val_fld_5122 card_eq_lem_300 A n ι _ _ K dep τ h_eq_hyp_5802 h_step_hyp_22504
  obtain ⟨convex_measure_eq_lem_200, -, -, -, -, -, -, convex_measure_eq_lem_940, convex_measure_eq_lem_834, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5784 K dep τ h_eq_hyp_5802.num h_step_hyp_22504
  obtain ⟨h_step_hyp_31716, I₁, -, h_le_hyp_1582⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl))
  obtain ⟨h_step_hyp_44274, I₂, hdisj, h_finrank_le_hyp_134⟩ := convex_measure_eq_lem_940 I₁ (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr))
  have h_eq_hyp_1408 := convex_measure_eq_lem_834 h_step_hyp_31716 (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl)) 0 0 h_step_hyp_44274 (fun _ _ => 0)
    (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_finrank_le_hyp_134 hdisj (by intro b x y h; rfl) h_le_hyp_1582.1
    (core_arithmetic_prop_lem_1916 h_le_hyp_1582) (fun _ => le_rfl) (by simp [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem])
  set Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52 := Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ Equiv.sumProdDistrib _ _ _ with IsConvexMeasureExistsPred82
  have h_step_hyp_41566 : ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) 0 := by
    have := convex_measure_eq_lem_200 _ _ _ h_eq_hyp_1408 (Equiv.sumProdDistrib (CoreArithmeticStruct12 K dep) (MatrixLinearNs1586 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [IsConvexMeasureExistsPred82]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_step_hyp_58742 : ConvexMeasureNs2086 (Z ∘ Prod.map Sum.inl id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_hyp_2582 : ConvexMeasureNs2086 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map (ArtinGaloisStruct12 K dep τ) id, witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map Sum.inl id) (matrix_linear_le_lem_4 K dep ∘ Sum.inl) (IsAbsLePred194 K dep τ)
    h_step_hyp_58742 (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size (.inl x)).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.1
  obtain ⟨yp, h_tendsto_hyp_20, hyp, -⟩ := val_fld_6108 K h_eq_hyp_5802 Z (matrix_linear_le_lem_4 K dep) (absAbsDef_14 K dep τ) h_step_hyp_41566
    (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size x).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.1
  have h_step_hyp_24456 : ∀ α : MatrixLinearNs1586 dep, K.PolynomialRingsNs10 (WittSubspaceNs18.int α) ((matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) α) := fun α => by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.kind.2 α]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.size _).1
  choose Θ hΘ using fun ω => val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)
    (mvpolyPolyDef_720 K dep τ ω) h_step_hyp_2582 h_step_hyp_24456 witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.2 ω)
  have ha0 : ∀ x : MatrixLinearNs1568 K dep × Fin n, x.1 ∉ Set.range Sum.inl → absDef_20 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_hyp_39296 : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1 :=
    val_fld_5122 K h_eq_hyp_5802.num Sum.inl Z _ _ _ _ _ _ h_step_hyp_41566.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (MatrixLinearNs1568 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ witt_subspace_eq_of_mvpoly_poly_lem_350.card.1
  obtain ⟨U, h, hU⟩ := card_eq_lem_300 K h_eq_hyp_5802.num Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ h_step_hyp_41566
    (combinatorics_graph_le_lem_824 h_eq_hyp_5802.num fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size x).2) hcard h_step_hyp_39296
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    lin_indep_submodule_disjoint_exists_lem := hdisj
    prop_fld_648 := fun x c => h_le_hyp_1582.1 (x, c)
    prop_fld_2392 := fun x c => h_finrank_le_hyp_134.1 (x, c)
    val_fld_160 := h_step_hyp_41566
    val_fld_3420 := h_step_hyp_2582
    val_fld_2600 := hy₀
    val_fld_4074 := h_step_hyp_39296
    detDef_6 := ⟨h_tendsto_hyp_20, hyp⟩
    prop_fld := fun ω => (hΘ ω).2.1
    prop_fld_1918 := fun ω => val_fld_5122 K h_eq_hyp_5802.num (ArtinGaloisStruct12 K dep τ) Z _ _ _ _ _ _ h_step_hyp_41566.1 witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582
      witt_subspace_eq_of_mvpoly_poly_lem_350.kind.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).1 (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).2 (hΘ ω).2.1
    card_eq_lem_300 := hU }⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
