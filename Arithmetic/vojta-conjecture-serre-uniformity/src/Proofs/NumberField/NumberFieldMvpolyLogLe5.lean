module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open aux_sym_4157 NumberField Height MvPolynomial Module
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field

namespace NumberFieldMvpolyNs19

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have aux_sym_8526 : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le aux_sym_8526 k b)

theorem aux_le_lem_6721 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (aux_le_lem_5421 hL.1 hi b).trans (hL.2 b)

theorem aux_sym_6714 {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : aux_sym_388 e H) (he : e ≤ e') : aux_sym_388 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem aux_lem_7501 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, hz⟩

theorem aux_lem_22205 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') : mvpolyDef_257 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem aux_lem_1919 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : AuxNs3351 (Sum.elim c' x') (Sum.elim c x)) : AuxNs3351 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end NumberFieldMvpolyNs19

open NumberFieldMvpolyNs19 in
theorem aux_lem_26510 : auxDef_9638 := by
  intro hTU h_step_24698 h_step_29959 h_step_26073 h_step_41943 aux_sym_5794 h_step_34781 aux_sym_9300 h_step_39657 G G' hL h_step_4500 h_step_4604 h_step_14129 h_step_42658 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_step_31185 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', aux_sym_1097, h_step_1663, h_step_40194, hSp, h_step_22640⟩ := h_step_14129 g σ ν F ρ S x v c hcard hρ hS hT h_step_31185
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (aux_lem_7501 (h_step_29959 G hG h_step_4500 g σ ν F S X c' x' c x h_step_40194 hSp hind)
      (aux_le_lem_6721 hL (by norm_num) g))
  obtain ⟨v', hT', hv', aux_sym_5952⟩ := h_step_41943 G hG h_step_4500 h_step_4604 g σ ν ρ S X c' x' hcard hρ h_step_40194 h_step_22640
    (h_step_24698 σ ν X.K F ρ x' x (aux_lem_1919 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aux_sym_1508, x₀, e, hFG, h_step_9515, h_step_4656⟩ := h_step_34781 hTU h_step_39657 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_step_34634, h_step_53804, hrel⟩ :=
    aux_sym_9300 G hG h_step_4500 hSR g σ ν S X c' x' v' aux_sym_1097 K₀ ι aux_sym_1508 x₀ e hcard h_step_1663 h_step_40194 hv' aux_sym_5952 hFG h_step_9515 h_step_4656
  rcases h_step_26073 G hG h_step_4500 h_step_42658 g σ ν S X c' x' 𝒢 h_step_40194 h_step_34634 F c x hSp with hE | ⟨z, h_step_50332, aux_sym_1439, hzx⟩
  · exact .inr (.inl (aux_lem_7501 hE (aux_le_lem_6721 hL (by norm_num) g)))
  have aux_sym_1515 := aux_sym_5794 hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_step_50332 _ (h_step_53804 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast aux_le_lem_6721 hL (by norm_num) g'
  refine .inr (.inr (aux_lem_22205 (hrel F g' r hg' hr z x v c h_step_50332 hzx aux_sym_1439 aux_sym_1515 hV ?_ ?_)
    (aux_le_lem_6721 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (log_le_lem_338 F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (aux_sym_6339 _)).trans (hc j)

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
