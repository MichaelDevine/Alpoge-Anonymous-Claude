import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs3218

variable {A : ConvexMeasureReductionNs} {n : ℕ}

theorem core_arithmetic_le_lem_2896 (L : CoreArithmeticGeneratorsNs A n) : 0 ≤ L.ε := by
  unfold CoreArithmeticGeneratorsNs.ε
  positivity

theorem core_arithmetic_le_lem_2256 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.h := by
  have matrix_eq_zero_lem_168 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold CoreArithmeticGeneratorsNs.h
  positivity

theorem core_arithmetic_le_lem_5734 {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.coreArithmeticDef_1400.2.2.1

theorem core_arithmetic_prop_lem_1954 (S : CoreArithmeticNs106 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.MatrixLinearCommNs Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.MatrixLinearCommNs Z w a y e' p' m' := by
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.finrank_le_lem_336)),
    fun P hP h_le_hyp_15198 => ⟨(hq P hP h_le_hyp_15198).1, fun E hE => ((hq P hP h_le_hyp_15198).2 E ?_).trans he⟩⟩
  unfold IsZmodZmodExistsPred4 at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, matrix_exists_lem_224⟩, hr⟩ := h Z IsConvexMeasureExistsPred82
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨polynomial_rings_eq_lem_7266, h_step_hyp_48574, matrix_exists_lem_224.trans hD⟩, core_arithmetic_prop_lem_1954 _ hr (mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_2896 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (core_arithmetic_le_lem_5734 hL))⟩

theorem mvpoly_poly_eq_lem_20 (hp : WittSubspaceNs398) (L : CoreArithmeticGeneratorsNs A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (hw : ∀ P, ConvexMeasureNs2250 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨ConvexMeasureReductionNs.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, ConvexMeasureNs2026.ConvexMeasureNs836.mono MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_iff_lem_104 (Nat.zero_le _),
    by simp [A.witt_subspace_eq_lem_1384]⟩, ?_⟩
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 CoreArithmeticNs106.AbelianHeightsLogDerivNs
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have matrix_linear_exists_lem_288 := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : tac_step_4 L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [tac_step_4, polynomialRingsDef_1168]
  rw [h0, convex_measure_iff_lem_82] at matrix_linear_exists_lem_288
  have h_step_hyp_26672 : A.primeDef_126 P 0 = 0 := convex_measure_iff_lem_82.1 (by rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584]; exact convex_measure_iff_lem_82.2 rfl)
  rw [matrix_linear_exists_lem_288, h_step_hyp_26672, dist_self]
  simp

theorem polynomial_rings_eq_lem_4394 (hp : WittSubspaceNs398) {L : CoreArithmeticGeneratorsNs A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨y, hy, hr⟩ := h Z IsConvexMeasureExistsPred82
  refine ⟨y, hy, ?_⟩
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 CoreArithmeticNs106.AbelianHeightsLogDerivNs at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ⟨(hq P hP h_le_hyp_15198).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP h_le_hyp_15198).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP h_le_hyp_15198).2 E hE

theorem core_arithmetic_prop_of_inj_lem_2 (hm : IsCoreArithmeticMemPred48) {L : CoreArithmeticGeneratorsNs A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoreArithmeticNs16) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, sum_eq_lem_32 w' α v = sum_eq_lem_32 w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 (Z' ∘ f) z 0 := by
    have := Arithmetic2.E.core_arithmetic_eq_lem_19060.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ IsConvexMeasureExistsPred82
  refine ⟨y, hy, ?_⟩
  unfold CoreArithmeticNs106.MatrixLinearCommNs CoreArithmeticNs106.ConvexMeasureNs2124 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ?_⟩
  have off : MatrixLinearNs2764 (convexMeasureDef_90 1 (Z' ∘ f)) (matrix_linear_exists_lem_20 (fun v => v ∘ f) Z') 0 := by
    change MatrixLinearNs370.card_abs_prod_le_lem (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [MatrixLinearNs370.card_abs_prod_le_lem]
  have combinatorics_graph_eq_of_sum_lem_38 : IsCoreArithmeticPropPred62 (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP h_le_hyp_15198)).carry Z' _ w' 1 0 (fun α => IsConvexMeasureExistsPred82.1 α) off combinatorics_graph_eq_of_sum_lem_38

theorem core_arithmetic_eq_lem_228 (hf : CoreArithmeticNs94) (hb : CombinatoricsGraphNs1022) {L : CoreArithmeticGeneratorsNs A n} (hL : L.WittSubspaceNs36) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨y, R, ⟨polynomial_rings_eq_lem_7266, -, hy⟩, hr⟩ := hB j Z IsConvexMeasureExistsPred82
  have hπ : 0 < L.π := hL.normDef_24.1
  have sumDef_588 : L.S.ConvexMeasureNs1988 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.combinatorics_graph_le_lem_2790.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.normDef_24.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normDef_24.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x IsConvexMeasureExistsPred82).1 L.S (fun _ => hz) P hP
    unfold IsZmodZmodExistsPred4 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.MatrixLinearCommNs Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact core_arithmetic_prop_lem_1954 _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [core_arithmetic_le_lem_2256 hL]
  have off : MatrixLinearNs2764 (convexMeasureDef_90 1 (matrix_linear_exists_lem_20 id Z)) Z L.π := by
    change MatrixLinearNs370.card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [MatrixLinearNs370.card_abs_prod_le_lem] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.combinatorics_graph_le_lem_2790.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos polynomial_rings_eq_lem_7266 hD hrep sumDef_588
    (fun α => IsConvexMeasureExistsPred82.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.normDef_24.2.2.2.2.1) hsum
  refine ⟨y', hy', core_arithmetic_prop_lem_1954 _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [core_arithmetic_le_lem_5734 hL]

end CoreArithmeticNs3218

theorem core_arithmetic_eq_lem_24446 : IsCoreArithmeticEqPred1632 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => CoreArithmeticNs3218.core_arithmetic_eq_lem_228 hf hb hL z hz hB j, fun z w =>
    ⟨CoreArithmeticNs3218.mvpoly_poly_eq_lem_20 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => CoreArithmeticNs3218.mono hL h hD hc, fun f hf ha => CoreArithmeticNs3218.polynomial_rings_eq_lem_4394 hp h f hf ha,
        fun f z' w' hf hz hw => CoreArithmeticNs3218.core_arithmetic_prop_of_inj_lem_2 hm h f z' w' hf hz hw⟩⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
