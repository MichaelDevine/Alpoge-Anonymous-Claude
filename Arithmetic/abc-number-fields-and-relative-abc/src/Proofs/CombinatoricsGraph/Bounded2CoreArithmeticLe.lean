import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

namespace CoreArithmeticNs94
variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem core_arithmetic_le_lem_280 (h : L.WittSubspaceNs36) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_eq_hyp_32 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_eq_hyp_32.trans hρ

private theorem core_arithmetic_le_lem_3780 (h : L.WittSubspaceNs36) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_le_hyp_6742 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [CoreArithmeticGeneratorsNs.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem core_arithmetic_le_lem_984 (h : L.WittSubspaceNs36) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_lt_hyp_852 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := core_arithmetic_le_lem_280 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_eq_hyp_32 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have cont_eq_lem_314 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_lt_hyp_1872 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.prop_fld_2326
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [CoreArithmeticGeneratorsNs.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [CoreArithmeticGeneratorsNs.ε]; positivity
        gcongr
end CoreArithmeticNs94

open CoreArithmeticNs94 in
theorem core_arithmetic_eq_lem_16110 : IsCoreArithmeticEqPred520 := by
  intro h_step_hyp_55342 h_eq_hyp_4872 h_step_hyp_44320 h_step_hyp_24776 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk polynomial_rings_eq_lem_7266 hD
    rep lin_indep_exists_lem loc off combinatorics_graph_eq_of_sum_lem_38 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_step_hyp_53444
  have two := core_arithmetic_le_lem_280 h
  have cpos : 0 < c := by rw [h_step_hyp_53444]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.ConvexMeasureReductionNs2 (k⁻¹ • y) := polynomial_rings_eq_lem_7266.smul k⁻¹
  obtain ⟨y₃, f₃, h_step_hyp_35848, D₃, d₃⟩ :=
    A.convex_measure_exists_lem_386 (f1.convex_measure_le_lem_8 c) (FilteredRingGrading.convex_measure_prop_lem_1338 (k⁻¹ • y) c) 1
  have convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_step_hyp_53444, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_step_hyp_35848
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.convex_measure_eq_lem_1554 k⁻¹ 0 y
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 g, ?_⟩, ?_⟩
  · change A.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y₃) ≤ D
    rw [A.convex_measure_eq_lem_2552 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).convex_measure_le_lem_8 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.convex_measure_eventually_lem_166 f1 c
      _ ≤ D := hD1
  refine (h_step_hyp_55342 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.normDef_24.1
  have hπ' : L.π ≤ 1 / 1000 := h.normDef_24.2.1
  have m1 := (h_step_hyp_24776 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have mvpolyPolyDef_862 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [mvpolyPolyDef_862] at m1
  have matrix_linear_le_lem_238 : L.S.AbelianHeightsLogDerivNs P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_step_hyp_44320 L.S P w E hP m1.1 hE.1
    have core_arithmetic_exists_lem_1322 : 0 ≤ tac_step_4 L.S a 0 := Real.sqrt_nonneg _
    have h_le_hyp_3694 : tac_step_4 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have matrix_eq_lem_630 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.prop_fld_2326
      calc tac_step_4 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ core_arithmetic_exists_lem_1322 (h_eq_hyp_4872 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt matrix_eq_lem_630]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_step_hyp_32724 : dist ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) (L.S.IsConvexMeasureExistsPred2 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := core_arithmetic_le_lem_984 h h_le_hyp_3694
      rwa [h_step_hyp_53444, NNReal.coe_natCast]
    have d1 : dist (A.primeDef_126 P y₃) (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ≤ 2 := by
      refine ((A.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) ≤ e := by
      rw [A.convex_measure_lt_lem_308]
      refine ((FilteredRingGrading.abs_integral_eq_lem_10 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.primeDef_126 P y₃) (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) (L.S.IsConvexMeasureExistsPred2 w a P E),
      dist_triangle (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) (L.S.IsConvexMeasureExistsPred2 w a P E)]
  have matrix_linear_le_lem_1950 := (h_step_hyp_24776 L.S P Z w a y₃ _ _ hP matrix_linear_le_lem_238).sum_ne_zero_of_abs_lem y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := lin_indep_exists_lem P hP
  have val_fld_864 := (h_step_hyp_24776 L.S P Z w a y₃ _ _ hP matrix_linear_le_lem_1950).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    combinatorics_graph_eq_of_sum_lem_38 (by linarith)
  have h_le_hyp_8334 : 0 ≤ L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) := by
    unfold CoreArithmeticNs106.coreArithmeticDef_620; positivity
  have h_eq_hyp_9596 := h.normDef_24.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_card_le_hyp_308 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := core_arithmetic_le_lem_3780 h
  refine (h_step_hyp_24776 L.S P Z' w' a (g • y₃) _ _ hP val_fld_864).sum_ne_zero_of_abs_lem (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights

variable {n : ℕ} {σ : Type}

private theorem combinatorics_graph_lt_of_sum_lem_8 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem combinatorics_graph_lt_of_sum_lem_6 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (coreArithmeticDef_992 o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← combinatorics_graph_lt_of_sum_lem_8 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coreArithmeticDef_992]
  split_ifs <;> simp

private theorem combinatorics_graph_lt_lem_704 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (α, j)) l = if l < o α then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [coreArithmeticDef_992]; split_ifs <;> rfl,
    combinatorics_graph_lt_of_sum_lem_8 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem combinatorics_graph_eq_lem_3448 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Heights.mass_2 n κ (fun j : Fin n => coreArithmeticDef_992 o (α, j)) = o α * κ := by
  rw [Heights.mass_2, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    combinatorics_graph_lt_of_sum_lem_6 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem sum_eq_lem_2596 [Fintype σ] [DecidableEq σ] {A : ConvexMeasureReductionNs} (S : CoreArithmeticNs106 A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 o q : ℝ)) (fun q => (coreArithmeticDef_992 o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [polynomialRingsDef_1168, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (coreArithmeticDef_992 o (α, i) : ℝ) * matrixMatrixDef_4 σ n S.κ (α, i) (β, j) * coreArithmeticDef_992 o' (β, j) =
        (coreArithmeticDef_992 o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [matrixMatrixDef_4, Ne.symm hβ]) (by simp),
      ← combinatorics_graph_lt_of_sum_lem_6 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [matrixMatrixDef_4, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    combinatorics_graph_lt_of_sum_lem_6 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem combinatorics_graph_eq_lem_5882 : IsCoreArithmeticEqPred2398 := by
  intro A n S σ _ _ o ho
  have linear_recurrence_eq_lem_476 := S.prop_fld_2326
  refine ⟨?_, ?_, fun α l => combinatorics_graph_lt_lem_704 o (ho α) l, fun o' ho' => sum_eq_lem_2596 S ho ho', ?_⟩
  · simp only [tac_step_4, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [sum_eq_lem_2596 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (coreArithmeticDef_992 o (α, i) : ℝ)).symm,
      combinatorics_graph_lt_of_sum_lem_6 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [combinatorics_graph_lt_lem_704 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [combinatorics_graph_eq_lem_3448 o (ho _), cardDef_82, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
