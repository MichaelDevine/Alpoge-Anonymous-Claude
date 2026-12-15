import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

variable {A : ConvexMeasureReductionNs} {n : ℕ}

private theorem core_arithmetic_le_lem_5202 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul deriv_coeff_nat_deg_le_lem_6 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem core_arithmetic_le_lem_2256 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.h := by
  have := core_arithmetic_le_lem_5202 hL
  unfold CoreArithmeticGeneratorsNs.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem core_arithmetic_lt_lem_752 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : L.IsLogPrimeEqPred = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.combinatorics_graph_le_lem_2790.1; omega : 0 < L.U)
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred CoreArithmeticGeneratorsNs.h
  field_simp

private theorem core_arithmetic_le_lem_6446 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  rw [core_arithmetic_lt_lem_752 hL]
  exact mul_nonneg (by positivity) (core_arithmetic_le_lem_2256 hL)

private theorem core_arithmetic_le_lem_2896 (L : CoreArithmeticGeneratorsNs A n) : 0 ≤ L.ε := by
  unfold CoreArithmeticGeneratorsNs.ε
  positivity

private theorem core_arithmetic_le_lem_5734 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.coreArithmeticDef_1400.2.2.1

private theorem core_arithmetic_le_lem_3310 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 2 * L.J ≤ L.μ₁ := by
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_5202 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) deriv_coeff_nat_deg_le_lem_6
  linarith [hL.coreArithmeticDef_1400.2.2.1]

private theorem core_arithmetic_prop_lem_1954 (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.MatrixLinearCommNs Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.MatrixLinearCommNs Z w a y e' p' m' := by
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.finrank_le_lem_336)),
    fun P hP h_le_hyp_15198 => ⟨(hq P hP h_le_hyp_15198).1, fun E hE => ((hq P hP h_le_hyp_15198).2 E ?_).trans he⟩⟩
  unfold IsZmodZmodExistsPred4 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem core_arithmetic_prop_of_card_lem_42 (hb : CombinatoricsGraphNs1022) {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → convexMeasureDef_52} {z : 𝒜 → ℝ} (IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.ConvexMeasureNs1988 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have val_fld_4070 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normDef_24.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x IsConvexMeasureExistsPred82).1 L.S hz P hP
  unfold IsZmodZmodExistsPred4 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem core_arithmetic_prop_lem_3006 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    absDef_178 (coreArithmeticDef_992 (n := n) o) (coreArithmeticDef_992 o') = coreArithmeticDef_992 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : CoreArithmeticGeneratorsNs A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem core_arithmetic_prop_lem_2118 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (hw : ∀ P, ConvexMeasureNs2250 P w) :
    L.MatrixLinearNs1664 z w 0 0 0 := by
  classical
  have h0 : coreArithmeticDef_992 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [coreArithmeticDef_992]
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem core_arithmetic_prop_lem_434 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.MatrixLinearNs1664 z w o D' c' := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.prop_fld_2326
  have h2 := mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_6446 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_2256 hL)
  linarith

private theorem core_arithmetic_prop_lem_2172 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) :
    L.MatrixLinearNs1664 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have deriv_coeff_nat_deg_le_lem_6 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.IsLogPrimeEqPred := by
    unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
    rw [le_div_iff₀ h_lt_hyp_678]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [core_arithmetic_le_lem_2256 hL]

private theorem core_arithmetic_prop_of_inj_lem_18 (hlb : CoreArithmeticNs3218) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.MatrixLinearNs1664 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [coreArithmeticDef_992, ho q.1 hq]

private theorem matrix_prop_of_det_lem_2 [DecidableEq σ] (artin_galois_eq_lem_782 : IsCoreArithmeticEqPred2042) (hb : CombinatoricsGraphNs1022) (matrix_det_le_of_cont_lem : IsMatrixDetNeZeroPred4)
    (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c) (g : Matrix σ σ A.CoreArithmeticNs16) (ho : ∀ α, o α ≤ n)
    (diff_det_eq_of_matrix_lem_6 : g.det ≠ 0) (diff_on_diff_exists_lem_8 : logNorm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.MatrixLinearNs1664 z (g * Matrix.of w) o D (c + 1) := by
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 CoreArithmeticGeneratorsNs.Lift CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, matrix_exists_lem_224⟩, hr⟩ := h Z IsConvexMeasureExistsPred82
  have sumDef_588 := core_arithmetic_prop_of_card_lem_42 hb hL IsConvexMeasureExistsPred82 hz hN
  refine ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, ?_⟩, ?_⟩
  · push_cast
    linarith [core_arithmetic_le_lem_6446 hL, core_arithmetic_le_lem_2256 hL]
  · have hunit := (artin_galois_eq_lem_782 L.S).unit g.det L.J diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8
    refine (artin_galois_eq_lem_782 L.S).mono ((artin_galois_eq_lem_782 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [core_arithmetic_le_lem_3310 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_step_hyp_40588⟩ := sumDef_588 P hP
      refine ⟨(matrix_det_le_of_cont_lem L.S P w E₀ o g hP hfr h_step_hyp_40588.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(matrix_det_le_of_cont_lem L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [core_arithmetic_le_lem_2896 L]

private theorem core_arithmetic_prop_of_inj_card_lem_2 (hb : CombinatoricsGraphNs1022) (hf : CoreArithmeticNs94) (h_step_hyp_24966 : IsCardDegSumExistsPred) (hL : L.WittSubspaceNs36)
    (h : L.MatrixLinearNs1664 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.CoreArithmeticNs16) (hf' : Function.Injective f) (hw : ∀ α v, sum_eq_lem_32 w α v = sum_eq_lem_32 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.MatrixLinearNs1664 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨convex_measure_eq_lem_200, -, -, -, -, -, -, convex_measure_eq_lem_940, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, convex_measure_eq_lem_704⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 CoreArithmeticGeneratorsNs.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := convex_measure_eq_lem_940 ∅ z
  have hV0 : ConvexMeasureNs2086 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, abs_eq_zero_lem_432])⟩
  have h_step_hyp_4658 : ConvexMeasureNs2086 (V ∘ f) (z ∘ f) 0 := convex_measure_eq_lem_200 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_704 (V ∘ f) Z' (z ∘ f) 0 0 h_step_hyp_4658 hZ'
  obtain ⟨y, ⟨polynomial_rings_eq_lem_7266, -, matrix_exists_lem_224⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [core_arithmetic_le_lem_6446 hL, core_arithmetic_le_lem_2256 hL]
  have hrep : L.S.MatrixLinearCommNs V w ((1 : ℝ≥0) • coreArithmeticDef_992 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact core_arithmetic_prop_lem_1954 _ hr le_rfl (by linarith [hL.normDef_24.1]) le_rfl
  have hoff : MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold MatrixLinearNs2764 at hg ⊢
    exact hg.trans (by linarith [hL.normDef_24.1])
  have h_step_hyp_10814 : IsCoreArithmeticPropPred62 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (coreArithmeticDef_992 o q : ℝ) ≤ L.U := (h_step_hyp_24966 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (coreArithmeticDef_992 o) y g 1 _ _ _ one_pos polynomial_rings_eq_lem_7266 hD
    hrep (core_arithmetic_prop_of_card_lem_42 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_step_hyp_10814 hcard hsum
  refine ⟨y', hy', core_arithmetic_prop_lem_1954 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [core_arithmetic_le_lem_2896 L]
  · push_cast
    linarith [core_arithmetic_le_lem_5734 hL]

private theorem core_arithmetic_prop_lem_710 (hlb : CoreArithmeticNs3218) (hls : CombinatoricsGraphNs786) (hL : L.WittSubspaceNs36) (h : L.MatrixLinearNs1664 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.CoreArithmeticNs16} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.MatrixLinearNs1664 z' w' o' D' c')
    (h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim z z') (coreArithmeticDef_992 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.IsLogPrimeEqPred) (c + c')) :
    L.MatrixLinearNs1664 (Sum.elim z z') (absDef_190 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨convex_measure_eq_lem_200, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.combinatorics_graph_le_lem_2790.1; omega : 2 ≤ L.U)
  have h0 := core_arithmetic_le_lem_2256 hL
  have det_eq_lem_278 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.IsLogPrimeEqPred / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [core_arithmetic_lt_lem_752 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_step_hyp_7150.card_le_of_mvpoly_poly_lem_20
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_step_hyp_7150.card_le_of_mvpoly_poly_lem_20
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at *
  intro Z IsConvexMeasureExistsPred82
  have h_step_hyp_45868 : ConvexMeasureNs2086 (Z ∘ Sum.inl) z 0 := convex_measure_eq_lem_200 Z (Sum.elim z z') 0 IsConvexMeasureExistsPred82 Function.Embedding.inl
  have h_step_hyp_32580 : ConvexMeasureNs2086 (Z ∘ Sum.inr) z' 0 := convex_measure_eq_lem_200 Z (Sum.elim z z') 0 IsConvexMeasureExistsPred82 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_step_hyp_18026, -, h_step_hyp_36156⟩, -⟩ := h _ h_step_hyp_45868
  obtain ⟨y₂, ⟨h_step_hyp_23408, -, h_eq_hyp_6900⟩, -⟩ := h' _ h_step_hyp_32580
  have n₁ := A.convex_measure_eq_zero_lem_348 h_step_hyp_18026
  have n₂ := A.convex_measure_eq_zero_lem_348 h_step_hyp_23408
  have hl₁ : L.Lift z w (coreArithmeticDef_992 o) (L.S.κ * D + c * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [core_arithmetic_le_lem_6446 hL]) le_rfl
  have hl₂ : L.Lift z' w' (coreArithmeticDef_992 o') (L.S.κ * D' + c' * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [core_arithmetic_le_lem_6446 hL]) le_rfl
  have e : L.S.κ * D + c * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2 + (L.S.κ * D' + c' * L.IsLogPrimeEqPred + L.IsLogPrimeEqPred / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred := by
    push_cast
    ring
  have h_eq_hyp_4860 := h_step_hyp_7150
  rw [← e, ← core_arithmetic_prop_lem_3006 o o'] at h_eq_hyp_4860
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [det_eq_lem_278 c hc])
    (by linarith [det_eq_lem_278 c' hc']) h_eq_hyp_4860 hl₁ hl₂
  rw [e, core_arithmetic_prop_lem_3006 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z IsConvexMeasureExistsPred82
  push_cast
  linarith [core_arithmetic_le_lem_6446 hL]

theorem core_arithmetic_eq_lem_16638 : IsCoreArithmeticEqPred1706 := by
  intro artin_galois_eq_lem_782 _ hb hf hlb hls h_step_hyp_24966 matrix_det_le_of_cont_lem A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨core_arithmetic_prop_lem_2118 hlb hL, fun h => ⟨fun _ _ hD hc => core_arithmetic_prop_lem_434 hlb hL h hD hc,
    core_arithmetic_prop_lem_2172 hlb hL h,
    fun g ho diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8 hg hz hN => matrix_prop_of_det_lem_2 artin_galois_eq_lem_782 hb matrix_det_le_of_cont_lem hL h g ho diff_det_eq_of_matrix_lem_6 diff_on_diff_exists_lem_8 hg hz hN,
    fun f hf' ho => core_arithmetic_prop_of_inj_lem_18 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => core_arithmetic_prop_of_inj_card_lem_2 hb hf h_step_hyp_24966 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_step_hyp_7150 h' => core_arithmetic_prop_lem_710 hlb hls hL h h' h_step_hyp_7150⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
