module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.ComplexAnalyticNs64

private theorem matrix_linear_prop_lem_824 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    AlgOfSize g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
        (CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _), by simp⟩

private theorem lin_indep_prop_lem_78 (X : ComplexAnalyticNs64) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem matrix_linear_prop_lem_496 (expansion : MatrixLinearNs1664.WittSubspaceNs58.SumStruct56) (X : ComplexAnalyticNs64) {g : ℕ} (hg : 2 ≤ g) :
    X.IsSubmoduleMemPred18 g X.D := by
  refine ⟨⟨X.vertical, lin_indep_prop_lem_78 X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact matrix_linear_prop_lem_824 _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem fin_place_log_le_lem (E : Finset Nat.Primes) : 0 ≤ mass_2 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem discr_log_abs_le_lem_54 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.tensor_liouville_le_lem_8 (i := 2) (by have := hG.core_arithmetic_le_lem_2840 g; omega) (by have := hG.artin_galois_le_lem_3310 2 g; omega)

private theorem matrix_linear_le_lem_1738 {G H G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hH : CoreArithmeticNs3170 H) (hGH : ∀ b, G^[99] b ≤ H b)
    (h_step_hyp_7694 : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := discr_log_abs_le_lem_54 hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.abelian_heights_le_lem_2 h3
  have h_eq_hyp_1048 : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.tensor_liouville_le_lem_8 h_eq_hyp_1048 h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := h_step_hyp_7694 g

theorem matrix_linear_le_lem_2466 : IsWittSubspaceLePred42 := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs h_le_hyp_13234 hΦ
  have hs : X.s ≤ n := hs
  have hG : CoreArithmeticNs3170 G := hA.1.1
  have hH : CoreArithmeticNs3170 H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have h_step_hyp_7694 : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', h_step_hyp_30148, -⟩ := id h_le_hyp_13234
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have h_le_hyp_4028 : X.SchemesCurvesNs180 (8 * (g + 1)) (G (8 * (g + 1))) J :=
    abelian_heights_prop_lem_410 X mono values hG hg₂ (discr_log_abs_le_lem_54 hG g)
      (fun b _ => (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (h_step_hyp_7694 b)))) h_le_hyp_13234
  have hΦ₂ := abelian_heights_le_lem_194 X hΦ hg₂
  have hD := matrix_linear_prop_lem_496 expansion X (g := 8 * (g + 1)) (by omega)
  have h_step_hyp_22378 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (matrix_linear_le_lem_1738 hG hH hGH h_step_hyp_7694 g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans h_step_hyp_30148.1 |>.trans_eq'
      (by push_cast; ring)
  have val_fld_4718 : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.witt_subspace_le_lem_236 _).trans' (by omega)
  have matrix_eq_zero_lem_168 : 0 < J := by nlinarith
  have h_sum_hyp_258 := fin_place_log_le_lem E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (mass_2 E + J / (2 * (g + 1))) J h_le_hyp_4028 hΦ₂ hD.1 with sumDef_264 | hbasis
  · exfalso
    have h_step_hyp_47292 : X.IsMatrixLinearPropPred40 H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (discr_log_abs_le_lem_54 hH g)
        (fun b _ => (hH.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (h_step_hyp_7694 b)) h_le_hyp_13234
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, h_lt_hyp_994, h_step_hyp_48670, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (mass_2 E + J / (2 * (g + 1))) J h_step_hyp_47292 hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) matrix_eq_zero_lem_168.le]) sumDef_264
    have h1 := below X' E Φ' r' g₁ v' J (by omega) h_lt_hyp_994 h_step_hyp_48670 hv'
    have h0 : X.matrixLinearDef_792 E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ mass_2 E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have h_deriv_mem_hyp_2 : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left matrix_eq_zero_lem_168.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left matrix_eq_zero_lem_168.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine abelian_heights_prop_of_prime_lem_32 X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end Arithmetic2.V.MatrixLinearNs768
