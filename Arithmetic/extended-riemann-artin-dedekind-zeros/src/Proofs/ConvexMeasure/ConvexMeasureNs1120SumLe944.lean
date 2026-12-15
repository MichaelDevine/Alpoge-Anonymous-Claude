module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1120

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem sum_le_lem_944 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := by
  let D' : ConvexMeasureNs2026.Data2 A.M k :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_iff_lem_104 }
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = 0 := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D']
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ 0 := by
    have h := WittSubspaceNs838.matrix_linear_le_lem_668 (D'.convex_measure_eq_lem_882 hp)
    rwa [h_eq_hyp_1778, Nat.cast_zero] at h
  have h_eq_hyp_8354 : (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [D'.sum_eq_lem_2154 hp]
    simp [D', FilteredRingGrading.convex_measure_eq_zero_lem_854]
  have hsq := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) = 0 := by
    have hc0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = 0 := le_antisymm h_mem_hyp_3636 (convex_measure_eq_zero_lem_728 _)
    rw [hc0, h_eq_hyp_8354] at hsq
    have h2 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := ConvexMeasureNs2026.sum_le_lem_754 D D' rfl p hp
  calc norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) + norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := rfl

theorem sum_le_lem_1198 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, norm_integral_eq_of_measurable_lem (D.z v)) * norm_integral_eq_of_measurable_lem x) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := abs_le_lem_606 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) x
  have h2 := sum_le_lem_944 D hp
  have h3 := convex_measure_eq_zero_lem_728 x
  have h4 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) * norm_integral_eq_of_measurable_lem x ≤ (∑ v, norm_integral_eq_of_measurable_lem (D.z v)) * norm_integral_eq_of_measurable_lem x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) x)
  linarith

theorem convex_measure_le_lem_3782 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : norm_integral_eq_of_measurable_lem y ≤ ε) : norm_integral_eq_of_measurable_lem z ≤ e₀ + a * ε := by
  have h1 := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 z (a • y)
  rw [convex_measure_eq_lem_6884] at h1
  have h2 : (a : ℝ) * norm_integral_eq_of_measurable_lem y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem convex_measure_eq_zero_lem_346 {c : ℕ} (hc : 1 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_le_hyp_14146 : ConvexMeasureNs326 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (h_le_hyp_11510 : σ' ≤ lo) (h_eq_hyp_6070 : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ coeff_ne_zero_of_val_lem
  obtain ⟨hlo, h_eq_hyp_1618⟩ := hs α j μ coeff_ne_zero_of_val_lem
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hβ : sc.T ^ c ≤ g.β := h_le_hyp_14146.2.2.2.1
  have h_abs_le_hyp_20 : Real.exp (g.K * g.η) ≤ sc.T := h_le_hyp_14146.2.2.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have h_le_hyp_2972 : 1 ≤ g.β := val_fld_5822.trans hβ
  have h_step_hyp_53404 : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.contNormDef
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_hyp_53404 g.val_fld_6058.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans h_abs_le_hyp_20) g.val_fld_5168.le
    linarith
  set B := g.β * sc.T with hB
  have h_le_hyp_5546 : 100 ≤ B := by nlinarith
  have h_le_hyp_7698 : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have h_le_hyp_64 : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have h_step_hyp_40434 : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right h_le_hyp_64 (mul_nonneg (by linarith) (by linarith))
    have val_fld_4718 : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem convex_measure_eq_zero_lem_120 {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    sumDef_196 n st = 0 ∧ sumDef_172 e n st = 0 ∧ sumDef_504 e n st = 0 ∧ sumDef_564 e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [sumDef_196, sumDef_172, sumDef_504, sumDef_564, sumIntegralDef, sumIntegralDef_12, IsPrimeSumIntegralNeZeroPred]

theorem convex_measure_eq_zero_of_zmod_lem_36 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)))
    (u : ℤ) (Z : towerBound → Box N) : (matrixLinearDef_1364 e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show ConvexMeasureNs1988.IsConvexMeasureExistsPred106 _ Z = 0
  unfold ConvexMeasureNs1988.IsConvexMeasureExistsPred106
  split_ifs with h
  · have h1 : (fun o => (mvpoly_poly_eq_lem_28 h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780
        (IsZmodZmodEqPred6 e J u))).Y (mvpoly_poly_eq_lem_28 h.choose Z) = 0 := by
      show (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780 (IsZmodZmodEqPred6 e J u)).Y (mvpoly_poly_eq_lem_28 h.choose Z) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (mvpoly_poly_eq_lem_28 h.choose Z o).1) = 0
      rw [h1, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
      show ConvexMeasureNs1988.IsConvexMeasureEqPred134 J _ = 0
      simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
    rw [hy]
    exact ConvexMeasureNs1308.convex_measure_eq_lem_4636 (PolynomialRingsNs52.convex_measure_eq_lem_4236 Z)
  · rfl

theorem convex_measure_le_of_log_card_lem_6 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : towerBound → Box N} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (val_fld_2864 : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := IsConvexMeasureExistsPred82.1
  have h_mem_hyp_862 : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := convex_measure_eq_lem_470 (W := w.A.toConvexMeasureNs210) hL h_eq_hyp_9734
  have h1 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) h_mem_hyp_862
  have h3 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hL
  have hcs := abs_le_lem_606 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o))
  have h_step_hyp_15810 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
    rcases (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact convex_measure_eq_zero_lem_728 _
    · nlinarith [le_abs_self (tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o))),
        convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)]
  have h4 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ^ 2 ≤ T ^ 2 := by rw [h3, IsConvexMeasureExistsPred82.H]; exact hT
  have h5 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ T :=
    (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) val_fld_2864 two_ne_zero).1 h4
  linarith

theorem convex_measure_le_lem_3214 {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (prop_fld_734 : ε₀ ≤ 1) (hx0 : 0 ≤ x) (h_le_hyp_2172 : x ≤ ε₀) (hxb : x ≤ b)
    (h_lt_hyp_202 : 0 ≤ hi) (h_le_hyp_3880 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans h_le_hyp_2172
  have h_le_hyp_4526 : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left h_le_hyp_2172 (mul_nonneg h_le_hyp_4526 hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left prop_fld_734 (mul_nonneg h_le_hyp_4526 hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have core_arithmetic_eq_lem_23628 : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) h_le_hyp_4526
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left h_le_hyp_2172 (mul_nonneg h_lt_hyp_202 (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have h_dvd_hyp_98 : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have matrix_linear_eq_lem_5150 : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem convex_measure_le_lem_1758 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨h_step_hyp_55408, hL⟩ := convex_measure_le_lem_2718 hS (2 * c₁ + 2)
  refine ⟨max h_step_hyp_55408 1, le_max_right _ _, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ h_step_hyp_55406 J σ' h_le_hyp_11510 h_eq_hyp_6070 Z h_step_hyp_21332
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : h_step_hyp_55408 ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have witt_subspace_eq_zero_lem_174 := convex_measure_eq_zero_lem_346 hc1 h_le_hyp_14146 hG hC hs hhi h_le_hyp_11510 h_eq_hyp_6070
  have hsq := (convex_measure_eq_zero_lem_120 e sc.n witt_subspace_eq_zero_lem_174).1
  have prop_fld_734 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J u hu).2.1 Z h_step_hyp_21332
    rw [hsq, sub_zero] at h2
    have h3 : norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h3
  refine ⟨witt_subspace_eq_zero_lem_174, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [convex_measure_eq_zero_of_zmod_lem_36]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.prop_fld_278 α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have matrix_linear_eq_lem_5150 : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have h_le_hyp_10286 : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) matrix_linear_eq_lem_5150
        rw [Real.log_exp] at h1
        exact h1.trans (h_step_hyp_55406 α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have h_le_hyp_2356 : 1 ≤ Θ ^ 2 := one_le_pow₀ h_le_hyp_10286
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR h_le_hyp_2356) hM1
      exact (hε u hu).trans (prop_fld_734.trans h1)
  · intro Γ f
    refine convex_measure_le_of_log_card_lem_6 w h_step_hyp_21332 f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have h_step_hyp_45072 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h_log_le_hyp_632 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.prop_fld_278 α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log val_fld_4070 h2).trans (hC.log_fld_2 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_log_le_hyp_632 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem convex_measure_le_of_sum_lem_26 {A' : MatrixLinearNs110} {n : ℕ} (D : ConvexMeasureNs2026.Data2 A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (prop_fld_734 : ε₀ ≤ 1)
    (h_le_hyp_2172 : norm_integral_eq_of_measurable_lem y ≤ ε₀) (hxb : norm_integral_eq_of_measurable_lem y ≤ b) (h_lt_hyp_202 : 0 ≤ hi) (h_le_hyp_3880 : 4 * hi ≤ k * σ')
    (hS : ∑ v, norm_integral_eq_of_measurable_lem (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) y := by
  have h1 := convex_measure_le_lem_3214 hk he₀ hσ hT hε prop_fld_734 (convex_measure_eq_zero_lem_728 y) h_le_hyp_2172 hxb h_lt_hyp_202 h_le_hyp_3880 hS
  have h2 := sum_le_lem_1198 D s y
  linarith

theorem convex_measure_eq_lem_2810 {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end ArtinDedekindLSeries.ConvexMeasureNs1120
