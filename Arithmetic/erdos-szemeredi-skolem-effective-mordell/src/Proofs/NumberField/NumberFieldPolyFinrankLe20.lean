module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V.aux_sym_7037

private lemma aux_le_lem_8078 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma aux_le_lem_1179 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (aux_le_lem_8078 hG x)

private lemma aux_le_lem_6273 {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have aux_sym_8526 := aux_le_lem_1179 hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := aux_sym_8526 b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := aux_le_lem_8078    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (aux_sym_8526 _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact aux_le_lem_8078 hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num) b
    _ ≤ G' b := hG' b

theorem aux_lem_20900 : auxDef_6412 := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD h_step_50477
  obtain ⟨h_step_2799, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (aux_decl_252 F K).encard + G n := h_step_2799 h_step_50477
    _ ≤ (G (aux_sym_2928 F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (aux_sym_2928 F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast aux_le_lem_6273 hL hgen

end AuxNs3019.AuxNs6255
