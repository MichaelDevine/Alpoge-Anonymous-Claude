module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.MvPolynomial.Mvpoly31
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs4735

namespace aux_sym_8946

variable {G L G' : ℕ → ℕ}

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : aux_sym_6190 e t) :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

theorem aux_le_lem_131 (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.aux_sym_117 g).le

theorem aux_le_lem_1945 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem aux_le_lem_8899 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.aux_sym_582 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.aux_le_lem_6 (hG.1.aux_sym_266 h₁ h₂))) (by norm_num)

theorem le_of_number_field_lem_43 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.logSumDef_13 y := by
  unfold Pair.logSumDef_13
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_le_lem_10105 (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem aux_lem_32903 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : auxDef_9927 G) (hV : auxDef_5776 L) :
    auxDef_3132 G' := by
  intro g P T m k N f p q hfb aux_sym_5417 hp hq F _ _ y hy
  have hg := aux_le_lem_131 hG g
  rcases hV (G g) P T m k N f p q (aux_sym_8916 hg hfb) (hF g P T m k N f hfb.1 aux_sym_5417)
    (fun i => aux_sym_6714 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (aux_lem_7501 (aux_le_lem_1945 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := aux_le_lem_10105 k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast aux_le_lem_8899 hG hL g _
    have hΛ := log_le_lem_509 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem aux_lem_10482 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : auxDef_9927 G) (hV : auxDef_9033 L) :
    auxDef_12794 G' := by
  intro g P T m k N f p q hfb aux_sym_5417 hp hq F _ _ y hy
  have hg := aux_le_lem_131 hG g
  rcases hV (G g) P T m k N f p q (aux_sym_8916 hg hfb) (hF g P T m k N f hfb.1 aux_sym_5417)
    (fun i => aux_sym_6714 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (aux_lem_7501 (aux_le_lem_8899 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := aux_le_lem_10105 k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast aux_le_lem_8899 hG hL g _
    simp only at hI ⊢
    linarith

theorem aux_lem_14684 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : auxDef_9927 G) (hV : auxDef_13057 L) :
    auxDef_11103 G' := by
  intro g P T m f hfb aux_sym_5417 hind F _ _ y hy
  have hg := aux_le_lem_131 hG g
  rcases hV (G g) P T m f (aux_sym_8916 hg hfb) (hF g P T m 0 _ f hfb.1 aux_sym_5417) hind F y hy with hE | hI
  · exact Or.inl (aux_lem_7501 (aux_le_lem_1945 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_1945 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast aux_le_lem_8899 hG hL g _
    have hΛ := log_le_lem_509 F
    have ht := mul_le_mul_of_nonneg_right hA (le_of_number_field_lem_43 P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem aux_lem_10500 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : auxDef_9927 G) (hV : auxDef_9059 L) :
    auxDef_4249 G' := by
  intro g P T m f hfb aux_sym_5417 hind F _ _ y hy
  have hg := aux_le_lem_131 hG g
  rcases hV (G g) P T m f (aux_sym_8916 hg hfb) (hF g P T m 0 _ f hfb.1 aux_sym_5417) hind F y hy with hE | hI
  · exact Or.inl (aux_lem_7501 (aux_le_lem_8899 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_1945 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast aux_le_lem_8899 hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (log_le_lem_509 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (le_of_number_field_lem_43 P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end aux_sym_8946

theorem aux_lem_21411 : auxDef_6392 := fun _ _ _ hG hL hF =>
  ⟨aux_sym_8946.aux_lem_32903 hG hL hF, aux_sym_8946.aux_lem_10482 hG hL hF, aux_sym_8946.aux_lem_14684 hG hL hF,
    aux_sym_8946.aux_lem_10500 hG hL hF⟩

end aux_sym_5167.AuxNs2660
