module
public import Proofs.NumberField.NumberFieldPlaceDerivation3
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix117
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121

private theorem aux_lem_11379 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    aux_sym_9536 g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact AuxNs3435.aux_sym_6714 hg (AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 _)
        (AuxNs3435.mvpoly_lem_66 (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      AuxNs3435.aux_sym_6714 (by omega) (AuxNs3435.mvpoly_lem_226 _), by simp⟩

private theorem lin_indep_lem_56 (X : AuxStruct121) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem aux_lem_7063 (expansion : aux_sym_6479.AuxNs370.intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {g : ℕ} (hg : 2 ≤ g) :
    X.derivationSubmoduleDef_10 g X.D := by
  refine ⟨⟨X.vertical, lin_indep_lem_56 X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact aux_lem_11379 _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem aux_sym_505 (E : Finset Nat.Primes) : 0 ≤ aux_sym_127 E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem aux_sym_10940 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.aux_sym_351 (i := 2) (by have := hG.aux_le_lem_4309 g; omega) (by have := hG.aux_le_lem_9459 2 g; omega)

private theorem aux_le_lem_7453 {G H G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hH : aux_sym_8606 H) (hGH : ∀ b, G^[99] b ≤ H b)
    (h_step_6764 : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := aux_sym_10940 hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.aux_le_lem_6 h3
  have h_step_6129 : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.aux_sym_351 h_step_6129 h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := h_step_6764 g

theorem aux_lem_33425 : auxDef_2652 := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs h_step_47722 hΦ
  have hs : X.s ≤ n := hs
  have hG : aux_sym_8606 G := hA.1.1
  have hH : aux_sym_8606 H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have h_step_6764 : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', h_step_26619, -⟩ := id h_step_47722
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have h_step_14730 : X.AuxNs1374 (8 * (g + 1)) (G (8 * (g + 1))) J :=
    aux_lem_18281 X mono values hG hg₂ (aux_sym_10940 hG g)
      (fun b _ => (hG.aux_sym_3857 (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (h_step_6764 b)))) h_step_47722
  have hΦ₂ := aux_sym_1765 X hΦ hg₂
  have hD := aux_lem_7063 expansion X (g := 8 * (g + 1)) (by omega)
  have h_step_19785 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (aux_le_lem_7453 hG hH hGH h_step_6764 g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans h_step_26619.1 |>.trans_eq'
      (by push_cast; ring)
  have aux_sym_7803 : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.aux_le_lem_2123 _).trans' (by omega)
  have aux_sym_5952 : 0 < J := by nlinarith
  have h_step_42243 := aux_sym_505 E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (aux_sym_127 E + J / (2 * (g + 1))) J h_step_14730 hΦ₂ hD.1 with aux_sym_4336 | hbasis
  · exfalso
    have h_step_41808 : X.aux_decl_607 H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (aux_sym_10940 hH g)
        (fun b _ => (hH.aux_sym_3857 (by norm_num) le_rfl).trans (h_step_6764 b)) h_step_47722
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, h_step_25076, h_step_43071, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (aux_sym_127 E + J / (2 * (g + 1))) J h_step_41808 hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) aux_sym_5952.le]) aux_sym_4336
    have h1 := below X' E Φ' r' g₁ v' J (by omega) h_step_25076 h_step_43071 hv'
    have h0 : X.aux_sym_5624 E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ aux_sym_127 E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have h_step_43498 : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left aux_sym_5952.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left aux_sym_5952.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine of_derivation_finset_lem_6 X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end aux_sym_5167.V.AuxNs1934
