module
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4169

open Height MvPolynomial Module NumberField aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_6354 {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ auxDef_5529 g n ∧
      2 * (n + 1) * D ≤ auxDef_5529 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_step_28395 : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have h_step_32644 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have aux_sym_2616 := Nat.mul_le_mul_left (n + 1) hg3
  have aux_sym_9157 := Nat.mul_le_mul_left (n + 1) h_step_28395
  have aux_sym_6272 := Nat.mul_le_mul_left (n + 1) h_step_32644
  unfold auxDef_5529
  constructor
  · nlinarith
  · nlinarith

theorem aux_le_lem_7494 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + auxDef_5529 g n + M) +
      aux_decl_644 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.aux_le_lem_4309 b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.aux_sym_582 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.aux_sym_582 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.aux_le_lem_9459 2 b)
  have aux_sym_10718 : g ^ 4 ≤ G^[3] b := hG.aux_sym_32 hgb (c 4 (by norm_num) 2 le_rfl)
  have aux_sym_8244 : g ^ 3 ≤ G^[3] b := hG.aux_sym_32 hgb (c 3 (by norm_num) 2 le_rfl)
  have aux_sym_9858 : 4 * g ^ 4 ≤ G^[4] b := hG.aux_sym_351 (c 4 (by norm_num) 3 (by norm_num)) aux_sym_10718
  have aux_sym_4567 : D ≤ G^[4] b := hD.trans (hG.aux_sym_351 (c 2 (by norm_num) 3 (by norm_num)) aux_sym_8244)
  have aux_sym_8961 : D + 1 ≤ G^[5] b := hG.aux_sym_266 aux_sym_4567 (c 1 (by norm_num) 4 (by norm_num))
  have aux_sym_8291 : 8 * g ^ 4 ≤ G^[4] b := hG.aux_sym_351 (c 8 (by norm_num) 3 (by norm_num)) aux_sym_10718
  have aux_sym_1340 : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.aux_sym_266 aux_sym_8291 (c 1 (by norm_num) 4 (by norm_num))
  have aux_sym_1186 : 2 * (n + 1) ≤ G^[3] b := hG.aux_sym_351 (c 2 (by norm_num) 2 le_rfl) hn1
  have aux_sym_4723 : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.aux_sym_351 (hG.up aux_sym_1186 (by norm_num)) aux_sym_1340
  have h_step_26002 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.aux_sym_351 aux_sym_4723 (hG.up aux_sym_4567 (by norm_num))
  have h_step_35475 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.aux_sym_266 h_step_26002 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.aux_sym_266 hgb (c 1 (by norm_num) 2 le_rfl)
  have aux_sym_9160 : (g + 1) ^ 8 ≤ G^[4] b := hG.aux_sym_32 g1 (c 8 (by norm_num) 3 (by norm_num))
  have h_step_40367 : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.aux_sym_351 (c 100 (by norm_num) 4 (by norm_num)) aux_sym_9160
  have hn' : auxDef_5529 g n ≤ G^[6] b := hG.aux_sym_351 h_step_40367 (hG.up hn1 (by norm_num))
  have hb' : g + auxDef_5529 g n + M ≤ G^[8] b :=
    hG.aux_sym_266 (hG.aux_sym_266 (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + auxDef_5529 g n + M) ≤ G^[10] b :=
    hG.aux_sym_351 (hG.up h_step_35475 (by norm_num)) (hG.aux_le_lem_6 hb')
  have aux_sym_3026 : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.aux_sym_351 ha hb)
  have aux_sym_7069 : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.aux_sym_32 hb ha)
  have aux_sym_2132 : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have aux_sym_7326 : Nat.card (Fin g → Fin M) ≤ G^[3] b := aux_sym_7069 (aux_sym_2132 hgb) (aux_sym_2132 hMb)
  have AuxStruct76 : Nat.card (aux_sym_10374 g M) ≤ G^[4] b := aux_sym_3026 aux_sym_7326 aux_sym_7326
  have h_step_43838 : Nat.card (auxDef_3815 g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans AuxStruct76
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × auxDef_3815 g M →
      Fin (D + 1)) ≤ G^[7] b :=
    aux_sym_7069 (aux_sym_2132 (hG.up aux_sym_4723 le_rfl)) (aux_sym_7069 (aux_sym_3026 (aux_sym_2132 aux_sym_9858) h_step_43838) (aux_sym_2132 aux_sym_8961))
  have aux_sym_1183 : Nat.card (Fin (4 * g ^ 4) → aux_sym_10374 g M × aux_sym_10374 g M) ≤ G^[6] b :=
    aux_sym_7069 (aux_sym_2132 (hG.up aux_sym_9858 (by norm_num))) (aux_sym_3026 AuxStruct76 AuxStruct76)
  have aux_sym_6445 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → auxDef_3815 g M) ×
      Fin g) ≤ G^[8] b :=
    aux_sym_7069 (aux_sym_2132 h_step_26002) (aux_sym_3026 (aux_sym_2132 (hG.up aux_sym_9858 (by norm_num)))
      (aux_sym_3026 (aux_sym_7069 (aux_sym_2132 (hG.up hgb (by norm_num))) h_step_43838) (aux_sym_2132 (hG.up hgb (by norm_num)))))
  have hS : aux_decl_644 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    aux_sym_3026 (hG.up T1 (by norm_num)) (aux_sym_3026 (hG.up aux_sym_1183 (by norm_num)) aux_sym_6445)
  exact hG.up (hG.aux_sym_266 t1 hS) (by norm_num)

theorem aux_lem_6912 (hL : matrixComplexDef_44) (hS : mvpolyLinearMapComplexDef_7) (hP : mvpolyLinearMapComplexDef_4)
    (hC : mvpolyMatrixDetDef) : AuxNs4169 := by
  intro M₁ G G' hGG' hsep h_step_43670 h_step_9445 g n hg
  obtain ⟨hpos, h_step_54826⟩ := hsep g (auxDef_5529 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ h_step_31858 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨h_step_40436, h_step_23302⟩ := aux_le_lem_6354 (n := n) hD
  have hconst := aux_le_lem_7494 hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, h_step_41195⟩ := (h_step_9445 g (auxDef_5529 g n) hg).2 M hM hdvd τ hτ L i y hy
  have h_step_20283 := mvpoly_matrix_le_of_number_field_lem hL hS hP hC (n' := auxDef_5529 g n) (m := m) hτ i H Λ
    h_step_31858 hD0 Ψ hΨ hhom (by omega)
    (h_step_54826 M hM hdvd τ hτ L i y hy)
    ((h_step_43670 g (auxDef_5529 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have h_step_1732 : ringHomComplexDef_4 i (fun E : Fin g → auxDef_3815 g M =>
      matrixDetComplexDef_47 M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [aux_sym_10466 i h_step_31858 E]⟩
  have aux_sym_8976 := h_step_41195 _ h_step_1732
  have aux_sym_8602 : 0 ≤ logHeight y := logHeight_nonneg _
  have h_step_40507 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (auxDef_5529 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (auxDef_5529 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ h_step_23302
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have h_step_39578 : Real.log (aux_decl_644 g M D m) ≤ aux_decl_644 g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have h_step_26306 : ((m * D + 1 : ℕ) : ℝ) * G (g + auxDef_5529 g n + M) + aux_decl_644 g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr aux_sym_8976) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε aux_sym_8602
  have aux_sym_8971 := mul_le_mul_of_nonneg_right (by linarith [h_step_26306, h_step_39578] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + auxDef_5529        g n + M) + Real.log (aux_decl_644 g M D m) ≤ G' (g + n + M)) h_step_40507
  have aux_sym_705 : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h_step_40507) hm1
  push_cast at h_step_20283 aux_sym_8971
  have aux_sym_8648 : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * aux_decl_970 (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × auxDef_3815 g M) L) := by
    linarith
  exact le_of_mul_le_mul_left aux_sym_8648 (by linarith)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4169
