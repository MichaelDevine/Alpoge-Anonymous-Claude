import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs3958PointsConvexMeasureZmod
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

section h_step_hyp_49078

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {S : CoreArithmeticNs1672 d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem abs_le_of_prime_zmod_lem_2 {P : Nat.Primes} (hP : P ∈ S.IsDisjointAbsPrimeEventuallyPred)
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hU : MatrixLinearNs1134 fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a) ≤ e) : |y.integrable_integral_eq_of_tendsto_lem| ≤ e := by
  have h := FilteredRingGrading.abs_le_lem_2170 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.primeDef_126 P y)
    (S.IsAbsExistsPred204 P E a)
  rw [MatrixLinearNs110.convex_measure_eq_lem_1674, (S.prop_fld_56 P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem zmod_le_of_card_lem_2 {Z : σ → convexMeasureDef_228} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : CoreArithmeticNs2784 S Z a y e p m)
    (h' : CoreArithmeticNs2784 S Z b y' e' p m') (hy : S.ArtinGaloisNs2078 y) (hy' : S.ArtinGaloisNs2078 y')
    (hF : ComplexAnalyticStruct8 S Z p m'') (hlt : m + m' + m'' + S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card) :
    ∃ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun ω α => E α ω) ∧
      dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a) ≤ e ∧ dist (A.primeDef_126 P y') (S.IsAbsExistsPred204 P E b) ≤ e' ∧
      dist y y' ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') + S.coreArithmeticDef_2036 ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ tensorLiouvilleDef_126 y y' + S.coreArithmeticDef_2036 ^ 2 / 2 := by
  have hM := card_le_lem_216 S _ _ _ _ (card_le_lem_216 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h h') hF)
    (combinatorics_graph_eq_lem_4054 S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := card_lt_lem_40 S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end h_step_hyp_49078

def IsCoreArithmeticEqPred2822 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S Z b y' e' p m' → S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' →
    CoreArithmeticNs2784 S Z (a + b) (y ⊞₂ y') (e + e' + S.coreArithmeticDef_2036) p (m + m' + S.coreArithmeticDef_304)

theorem core_arithmetic_eq_lem_21324 : IsCoreArithmeticEqPred2822 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := core_arithmetic_eq_lem_10030 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  change dist (A.primeDef_126 P (y ⊞₂ y')) (S.IsAbsExistsPred204 P E (a + b)) ≤ _
  rw [(S.prop_fld_56 P hP).add E a b hE.1]
  exact hT P hP h_le_hyp_15198 E hE

def IsCardAbsLePred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S Z b y' e' p m' → S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' →
        ComplexAnalyticStruct8 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card →
    |dist y y' - coreArithmeticDef_1642 S a b| ≤ e + e' + S.coreArithmeticDef_2036 ∧
      |tensorLiouvilleDef_126 y y' - sumDef_54 S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * coreArithmeticDef_1642 S b 0 + e' * norm_integral_eq_of_measurable_lem y + S.coreArithmeticDef_2036 ^ 2 / 2

theorem core_arithmetic_eq_lem_6624 : IsCardAbsLePred2 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := zmod_le_of_card_lem_2 h h' hy hy' hF hlt
  obtain ⟨hdist, -, h_step_hyp_9926⟩ := convex_measure_eq_lem_3894 S P E a b hP hU
  have hnb := (convex_measure_eq_lem_3894 S P E b a hP hU).2.1
  have hlip : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul y y'
  have h_eq_hyp_7928 := MatrixLinearNs110.convex_measure_le_lem_922 P y y'
  constructor
  · have q := dist_dist_dist_le (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsAbsExistsPred204 P E a) (S.IsAbsExistsPred204 P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (abs_le_lem_896 (A.primeDef_126 P y) (A.primeDef_126 P y') (S.IsAbsExistsPred204 P E b))
    have i₂ := abs_le.1 (abs_le_lem_896 (S.IsAbsExistsPred204 P E b) (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a))
    rw [convex_measure_eq_lem_500 (S.IsAbsExistsPred204 P E b), convex_measure_eq_lem_500 (S.IsAbsExistsPred204 P E b), hnb] at i₂
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584] at i₁
    have m₁ : norm_integral_eq_of_measurable_lem y * dist (A.primeDef_126 P y') (S.IsAbsExistsPred204 P E b) ≤ e' * norm_integral_eq_of_measurable_lem y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (convex_measure_eq_zero_lem_728 _)
    have m₂ : coreArithmeticDef_1642 S b 0 * dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a) ≤ e * coreArithmeticDef_1642 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← h_step_hyp_9926, abs_le]
    generalize S.coreArithmeticDef_2036 ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def IsCardAbsLePred18 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → ComplexAnalyticStruct8 S Z p m'' → m + m'' < S.IsDisjointAbsPrimeEventuallyPred.card →
    |norm_integral_eq_of_measurable_lem y - coreArithmeticDef_1642 S a 0| ≤ e ∧ |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - coreArithmeticDef_1642 S a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e

theorem core_arithmetic_eq_lem_22062 : IsCardAbsLePred18 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := card_lt_lem_40 S _ _ (card_le_lem_216 S _ _ _ _ h hF) hlt
  have hd : dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a) ≤ e := hT E hE
  have hn := (convex_measure_eq_lem_3894 S P E a a hP hE.1).2.1
  have hm : (S.IsAbsExistsPred204 P E a).integrable_integral_eq_of_tendsto_lem = 0 := (S.prop_fld_56 P hP).mean E a hE.1
  have hyc : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
    rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, MatrixLinearNs110.convex_measure_eq_lem_7690, ← MatrixLinearNs110.convex_measure_eq_lem_1674 P y]
    rfl
  have h_step_hyp_47580 : (S.IsAbsExistsPred204 P E a).matrix_linear_eq_lem_3254 = S.IsAbsExistsPred204 P E a := by
    rw [show (S.IsAbsExistsPred204 P E a).matrix_linear_eq_lem_3254 = (S.IsAbsExistsPred204 P E a).convex_measure_eq_lem_126 (-(S.IsAbsExistsPred204 P E a).integrable_integral_eq_of_tendsto_lem) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, abs_le_of_prime_zmod_lem_2 hP hE.1 hd⟩
  · rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P y.matrix_linear_eq_lem_3254, hyc, ← hn, ← h_step_hyp_47580]
    exact (abs_dist_sub_le _ _ 0).trans
      ((FilteredRingGrading.abs_le_lem_1176 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def IsCardAbsLtPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S Z b y' e' p m' → S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' →
        ComplexAnalyticStruct8 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card →
    |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - sumDef_54 S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * coreArithmeticDef_1642 S b 0 + e' * norm_integral_eq_of_measurable_lem y + S.coreArithmeticDef_2036 ^ 2 / 2 + e * e'

theorem core_arithmetic_eq_lem_12184 : IsCardAbsLtPred := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (core_arithmetic_eq_lem_6624 S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := zmod_le_of_card_lem_2 h h' hy hy' hF hlt
  have h_step_hyp_56996 := abs_le_of_prime_zmod_lem_2 hP hU d₁
  have mvpoly_poly_tot_deg_le_lem_206 := abs_le.1 <| (abs_mul y.integrable_integral_eq_of_tendsto_lem y'.integrable_integral_eq_of_tendsto_lem).trans_le <|
    mul_le_mul h_step_hyp_56996 (abs_le_of_prime_zmod_lem_2 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans h_step_hyp_56996)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.coreArithmeticDef_2036 ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, mvpoly_poly_tot_deg_le_lem_206.1, mvpoly_poly_tot_deg_le_lem_206.2]

end ExplicitBounds.CoreArithmeticNs3958
