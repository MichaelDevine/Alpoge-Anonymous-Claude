module
public import Proofs.AbelianHeights.PolynomialRingsNs1430AlgebraLogHeightEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430

open Height MvPolynomial Module NumberField Arithmetic2.V.EffectiveForm

theorem abelian_heights_le_lem_684 {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ wittSubspaceDef_444 g n ∧
      2 * (n + 1) * D ≤ wittSubspaceDef_444 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_le_hyp_7930 : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_le_hyp_9156 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have linear_recurrence_eq_lem_228 := Nat.mul_le_mul_left (n + 1) hg3
  have linear_recurrence_eq_lem_836 := Nat.mul_le_mul_left (n + 1) h_le_hyp_7930
  have matrix_linear_eq_zero_lem_944 := Nat.mul_le_mul_left (n + 1) h_le_hyp_9156
  unfold wittSubspaceDef_444
  constructor
  · nlinarith
  · nlinarith

theorem abelian_heights_le_lem_836 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + wittSubspaceDef_444 g n + M) +
      IsCardLePred44 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.core_arithmetic_le_lem_2840 b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.core_arithmetic_le_lem_262 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.core_arithmetic_le_lem_262 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.artin_galois_le_lem_3310 2 b)
  have artin_galois_eq_lem_10278 : g ^ 4 ≤ G^[3] b := hG.artin_galois_le_of_nat_deg_lem hgb (c 4 (by norm_num) 2 le_rfl)
  have coreArithmeticDef_2204 : g ^ 3 ≤ G^[3] b := hG.artin_galois_le_of_nat_deg_lem hgb (c 3 (by norm_num) 2 le_rfl)
  have witt_subspace_eq_lem_3180 : 4 * g ^ 4 ≤ G^[4] b := hG.tensor_liouville_le_lem_8 (c 4 (by norm_num) 3 (by norm_num)) artin_galois_eq_lem_10278
  have PolynomialRingsNs1000 : D ≤ G^[4] b := hD.trans (hG.tensor_liouville_le_lem_8 (c 2 (by norm_num) 3 (by norm_num)) coreArithmeticDef_2204)
  have CoreArithmeticNs3312 : D + 1 ≤ G^[5] b := hG.log_le_lem_14 PolynomialRingsNs1000 (c 1 (by norm_num) 4 (by norm_num))
  have witt_subspace_eq_lem_2668 : 8 * g ^ 4 ≤ G^[4] b := hG.tensor_liouville_le_lem_8 (c 8 (by norm_num) 3 (by norm_num)) artin_galois_eq_lem_10278
  have core_arithmetic_eq_lem_2660 : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.log_le_lem_14 witt_subspace_eq_lem_2668 (c 1 (by norm_num) 4 (by norm_num))
  have convexMeasureDef_106 : 2 * (n + 1) ≤ G^[3] b := hG.tensor_liouville_le_lem_8 (c 2 (by norm_num) 2 le_rfl) hn1
  have val_fld_2816 : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.tensor_liouville_le_lem_8 (hG.up convexMeasureDef_106 (by norm_num)) core_arithmetic_eq_lem_2660
  have h_step_hyp_29434 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.tensor_liouville_le_lem_8 val_fld_2816 (hG.up PolynomialRingsNs1000 (by norm_num))
  have h_step_hyp_40188 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.log_le_lem_14 h_step_hyp_29434 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.log_le_lem_14 hgb (c 1 (by norm_num) 2 le_rfl)
  have matrix_linear_eq_lem_11610 : (g + 1) ^ 8 ≤ G^[4] b := hG.artin_galois_le_of_nat_deg_lem g1 (c 8 (by norm_num) 3 (by norm_num))
  have h_le_hyp_11280 : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.tensor_liouville_le_lem_8 (c 100 (by norm_num) 4 (by norm_num)) matrix_linear_eq_lem_11610
  have hn' : wittSubspaceDef_444 g n ≤ G^[6] b := hG.tensor_liouville_le_lem_8 h_le_hyp_11280 (hG.up hn1 (by norm_num))
  have hb' : g + wittSubspaceDef_444 g n + M ≤ G^[8] b :=
    hG.log_le_lem_14 (hG.log_le_lem_14 (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + wittSubspaceDef_444 g n + M) ≤ G^[10] b :=
    hG.tensor_liouville_le_lem_8 (hG.up h_step_hyp_40188 (by norm_num)) (hG.abelian_heights_le_lem_2 hb')
  have card_le_lem_316 : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.tensor_liouville_le_lem_8 ha hb)
  have card_le_lem_778 : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.artin_galois_le_of_nat_deg_lem hb ha)
  have abelian_heights_eq_lem_562 : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have MatrixLinearNs1858 : Nat.card (Fin g → Fin M) ≤ G^[3] b := card_le_lem_778 (abelian_heights_eq_lem_562 hgb) (abelian_heights_eq_lem_562 hMb)
  have CoreArithmeticNs812 : Nat.card (CoreArithmeticNs3768 g M) ≤ G^[4] b := card_le_lem_316 MatrixLinearNs1858 MatrixLinearNs1858
  have h_card_hyp_138 : Nat.card (MatrixStruct28 g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans CoreArithmeticNs812
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × MatrixStruct28 g M →
      Fin (D + 1)) ≤ G^[7] b :=
    card_le_lem_778 (abelian_heights_eq_lem_562 (hG.up val_fld_2816 le_rfl)) (card_le_lem_778 (card_le_lem_316 (abelian_heights_eq_lem_562 witt_subspace_eq_lem_3180) h_card_hyp_138) (abelian_heights_eq_lem_562 CoreArithmeticNs3312))
  have MatrixLinearNs352 : Nat.card (Fin (4 * g ^ 4) → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ≤ G^[6] b :=
    card_le_lem_778 (abelian_heights_eq_lem_562 (hG.up witt_subspace_eq_lem_3180 (by norm_num))) (card_le_lem_316 CoreArithmeticNs812 CoreArithmeticNs812)
  have PolynomialRingsNs1402 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → MatrixStruct28 g M) ×
      Fin g) ≤ G^[8] b :=
    card_le_lem_778 (abelian_heights_eq_lem_562 h_step_hyp_29434) (card_le_lem_316 (abelian_heights_eq_lem_562 (hG.up witt_subspace_eq_lem_3180 (by norm_num)))
      (card_le_lem_316 (card_le_lem_778 (abelian_heights_eq_lem_562 (hG.up hgb (by norm_num))) h_card_hyp_138) (abelian_heights_eq_lem_562 (hG.up hgb (by norm_num)))))
  have hS : IsCardLePred44 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    card_le_lem_316 (hG.up T1 (by norm_num)) (card_le_lem_316 (hG.up MatrixLinearNs352 (by norm_num)) PolynomialRingsNs1402)
  exact hG.up (hG.log_le_lem_14 t1 hS) (by norm_num)

theorem abelian_heights_prop_lem_164 (hL : IsMatrixEqPred20) (hS : IsMvpolyPolyTotDegExistsPred48) (hP : IsMvpolyPolyProdEqPred2)
    (hC : IsMvpolyPolyMatrixEqPred) : PolynomialRingsNs1430 := by
  intro M₁ G G' hGG' hsep h_eq_hyp_7622 h_eq_hyp_1620 g n hg
  obtain ⟨hpos, h_step_hyp_61926⟩ := hsep g (wittSubspaceDef_444 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ h_log_height_hyp_54 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨h_nat_deg_hyp_56, h_le_hyp_6498⟩ := abelian_heights_le_lem_684 (n := n) hD
  have hconst := abelian_heights_le_lem_836 hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, h_step_hyp_46626⟩ := (h_eq_hyp_1620 g (wittSubspaceDef_444 g n) hg).2 M hM hdvd τ hτ L i y hy
  have h_norm_lt_hyp_26 := abelian_heights_prop_of_mvpoly_poly_lem_6 hL hS hP hC (n' := wittSubspaceDef_444 g n) (m := m) hτ i H Λ
    h_log_height_hyp_54 hD0 Ψ hΨ hhom (by omega)
    (h_step_hyp_61926 M hM hdvd τ hτ L i y hy)
    ((h_eq_hyp_7622 g (wittSubspaceDef_444 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have h_step_hyp_2004 : IsAbelianHeightsExistsPred10 i (fun E : Fin g → MatrixStruct28 g M =>
      matrixDetMatrixDef_14 M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [matrix_det_eq_lem_366 i h_log_height_hyp_54 E]⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_46626 _ h_step_hyp_2004
  have infPlaceFinPlaceDiscrDef : 0 ≤ logHeight y := logHeight_nonneg _
  have h_finrank_le_hyp_120 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (wittSubspaceDef_444 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (wittSubspaceDef_444 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ h_le_hyp_6498
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have h_log_hyp_372 : Real.log (IsCardLePred44 g M D m) ≤ IsCardLePred44 g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have h_lt_hyp_1068 : ((m * D + 1 : ℕ) : ℝ) * G (g + wittSubspaceDef_444 g n + M) + IsCardLePred44 g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr polynomial_rings_le_of_mvpoly_poly_lem_152) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε infPlaceFinPlaceDiscrDef
  have MatrixLinearNs2338 := mul_le_mul_of_nonneg_right (by linarith [h_lt_hyp_1068, h_log_hyp_372] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + wittSubspaceDef_444        g n + M) + Real.log (IsCardLePred44 g M D m) ≤ G' (g + n + M)) h_finrank_le_hyp_120
  have MatrixLinearNs224 : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h_finrank_le_hyp_120) hm1
  push_cast at h_norm_lt_hyp_26 MatrixLinearNs2338
  have PolynomialRingsNs1828 : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * coeffHeight (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × MatrixStruct28 g M) L) := by
    linarith
  exact le_of_mul_le_mul_left PolynomialRingsNs1828 (by linarith)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430
