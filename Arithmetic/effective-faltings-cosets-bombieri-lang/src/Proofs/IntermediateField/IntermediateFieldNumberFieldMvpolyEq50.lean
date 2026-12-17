module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace18

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] [CharZero F]

private theorem eq_of_intermediate_field_lem_46 (E : IntermediateField ℚ F) (a b : E) :
    (fun i => ((![a, b] i : E) : F)) = ![(a : F), (b : F)] := by
  funext i
  fin_cases i <;> rfl

private theorem alg_hom_eval_eq_of_intermediate_field_lem (E : IntermediateField ℚ F) (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    eval (fun i => (x i : F)) (p.map (algebraMap E F)) = (eval x p : F) := by
  rw [eval_map]
  have H := eval₂_comp_left (algebraMap E F) (RingHom.id E) x p
  simp only [RingHom.comp_id] at H
  exact H.symm

private theorem iff_of_intermediate_field_alg_hom_lem_3 (hR : AuxNs3017) (E : IntermediateField ℚ F) {δ : ℕ}
    (f : AuxNs2124 F δ) (h : AuxNs2124 E δ) (c : F) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) : h.AuxNs3507 ↔ f.AuxNs3507 := by
  have H := hR F E δ f h c hc hf
  unfold AuxNs2124.AuxNs3507
  rw [H, H, H, eq_of_intermediate_field_lem_46, eq_of_intermediate_field_lem_46, eq_of_intermediate_field_lem_46]
  simp

private theorem aux_eq_lem_2756 (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

private theorem alg_hom_eq_of_intermediate_field_matrix_lem (E : IntermediateField ℚ F) {δ : ℕ} (f g' : AuxNs2124 F δ) (h g : AuxNs2124 E δ)
    (c : F) (M : GL (Fin 2) E) (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e)
    (hg : h.AuxNs39 g M) (hg' : f.AuxNs39 g' (Matrix.GeneralLinearGroup.map (algebraMap E F) M)) (e : Fin 2) :
    (g.form e).map (algebraMap E F) = C c * g'.form e := by
  have hinf : (Set.range (algebraMap E F)).Infinite :=
    Set.infinite_range_of_injective (algebraMap E F).injective
  refine funext_set (fun _ => Set.range (algebraMap E F)) (fun _ => hinf) fun y hy => ?_
  choose x hx using fun i => hy i (Set.mem_univ i)
  obtain rfl : y = fun i => (x i : F) := funext fun i => (hx i).symm
  set z := ((M⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).mulVec x with hz
  have hxz : x = (M : Matrix (Fin 2) (Fin 2) E).mulVec z := by
    rw [hz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hh : (fun j => ((h.lift z j : E) : F)) = c • f.lift (fun i => (z i : F)) := by
    funext j
    simp only [AuxNs2124.lift, Pi.smul_apply, smul_eq_mul]
    rw [← alg_hom_eval_eq_of_intermediate_field_lem, hf, eval_mul, eval_C]
  have hcoe : ∀ v : Fin 2 → E, (fun i => (((M : Matrix (Fin 2) (Fin 2) E).mulVec v i : E) : F)) =
      ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (v i : F)) := by
    intro v
    funext i
    exact RingHom.map_mulVec (algebraMap E F) _ v i
  rw [alg_hom_eval_eq_of_intermediate_field_lem, eval_mul, eval_C]
  calc ((eval x (g.form e) : E) : F) = ((g.lift ((M : Matrix (Fin 2) (Fin 2) E).mulVec z) e : E) : F) := by
        rw [← hxz]; rfl
    _ = (((M : Matrix (Fin 2) (Fin 2) E).mulVec (h.lift z) e : E) : F) := by rw [hg z]
    _ = _ := congrFun (hcoe _) e
    _ = c * ((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (f.lift (fun i => (z i : F))) e := by
        rw [hh, Matrix.mulVec_smul]; rfl
    _ = c * g'.lift (((Matrix.GeneralLinearGroup.map (algebraMap E F) M : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F).mulVec (fun i => (z i : F))) e := by rw [hg']
    _ = c * eval (fun i => (x i : F)) (g'.form e) := by rw [← hcoe, ← hxz]; rfl

private theorem finrank_coeff_of_intermediate_field_lem (hL : intermediateFieldNumberFieldFinrankDef_22) {K : Type} [Field K] [NumberField K]
    (E : IntermediateField ℚ K) {δ : ℕ} (f : AuxNs2124 K δ) (h : AuxNs2124 E δ) (c : K) (hc : c ≠ 0)
    (hf : ∀ e, (h.form e).map (algebraMap E K) = C c * f.form e) (m : Fin 2 × Fin (δ + 1) → Fin 2 →₀ ℕ) :
    logHeight (fun p => (f.form p.1).coeff (m p)) =
      finrank E K * logHeight (fun p => (h.form p.1).coeff (m p)) := by
  have H : (fun p => (f.form p.1).coeff (m p)) = c⁻¹ • fun p => (((h.form p.1).coeff (m p) : E) : K) := by
    funext p
    have hp := congrArg (fun q => q.coeff (m p)) (hf p.1)
    rw [coeff_map, coeff_C_mul] at hp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (((h.form p.1).coeff (m p) : E) : K) = algebraMap E K ((h.form p.1).coeff (m p)) from rfl, hp,
      inv_mul_cancel_left₀ hc]
  rw [H, logHeight_smul_eq_logHeight _ (inv_ne_zero hc)]
  exact hL K E _ _

theorem aux_lem_18690 : auxDef_698 := by
  intro hR hX hL K _ _ δ f c h aux_sym_2099 hc hf
  have hpre := hR K _ δ f h c hc hf
  refine ⟨(iff_of_intermediate_field_alg_hom_lem_3 hR _ f h c hc hf).2 aux_sym_2099.1, fun g M hg hgf => ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hX K δ f (Matrix.GeneralLinearGroup.map (algebraMap _ K) M)
    have hgg' := alg_hom_eq_of_intermediate_field_matrix_lem _ f g' h g c M hf hg hg'
    have hle := aux_sym_2099.2 g' _ hg' ((iff_of_intermediate_field_alg_hom_lem_3 hR _ g' g c hc hgg').1 hgf)
    unfold AuxNs2124.size at hle ⊢
    rw [finrank_coeff_of_intermediate_field_lem hL _ f h c hc hf, finrank_coeff_of_intermediate_field_lem hL _ g' g c hc hgg'] at hle
    have hpos : (0 : ℝ) < finrank (IntermediateField.adjoin ℚ {t : K | f.auxDef_7416 ![t, 1]}) K := by
      exact_mod_cast Module.finrank_pos
    have := le_of_mul_le_mul_left (le_of_add_le_add_right hle) hpos
    linarith
  · have h_step_10179 : {t : IntermediateField.adjoin ℚ {t : K | f.auxDef_7416 ![t, 1]} | h.auxDef_7416 ![t, 1]} =
        (↑) ⁻¹' {t : K | f.auxDef_7416 ![t, 1]} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpre, eq_of_intermediate_field_lem_46, IntermediateField.coe_one]
    rw [h_step_10179]
    exact aux_eq_lem_2756 _

end aux_sym_5167.AuxNs1607
