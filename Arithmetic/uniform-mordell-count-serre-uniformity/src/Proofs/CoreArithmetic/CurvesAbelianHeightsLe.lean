module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm

private lemma abelian_heights_le_lem_890 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma witt_subspace_le_lem_132 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (abelian_heights_le_lem_890 hG x)

private lemma core_arithmetic_le_lem_4084 {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have coreArithmeticDef_2274 := witt_subspace_le_lem_132 hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := coreArithmeticDef_2274 b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := abelian_heights_le_lem_890    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (coreArithmeticDef_2274 _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact abelian_heights_le_lem_890 hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num) b
    _ ≤ G' b := hG' b

theorem core_arithmetic_eq_lem_16132 : IsArtinGaloisEqPred1014 := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD h_prod_le_hyp_18
  obtain ⟨h_exists_hyp_20, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (points_2 F K).encard + G n := h_exists_hyp_20 h_prod_le_hyp_18
    _ ≤ (G (genus F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (genus F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast core_arithmetic_le_lem_4084 hL hgen

end Corollaries.Curves
