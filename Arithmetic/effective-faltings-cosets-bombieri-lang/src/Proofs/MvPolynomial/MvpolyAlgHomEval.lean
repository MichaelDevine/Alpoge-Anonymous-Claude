module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom32
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

open AuxNs3869 AuxNs828 AuxNs6488 in
theorem aux_lem_11695 : AuxNs3869 := by
  intro G G' aux_sym_5952 hT h_step_15831 h_step_12641 aux_sym_8237 S g θ hA L _ _ _ _ δ h_step_20190 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, aux_sym_5944, h_step_16860, h_step_18853, hn, h_step_22317, hV, h_step_4081, hfh, hfe, h_step_15663, aux_sym_446, hinv⟩ :=
    mvpoly_alg_hom_le_lem_5 aux_sym_5952.1 hT h_step_15831 h_step_12641 aux_sym_8237 S hA hδ hH he h0
  have h_step_41701 : G^[5] g + 15 ≤ G^[20] g := by
    have := aux_sym_5952.1.aux_le_lem_9459 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := aux_le_lem_10256 aux_sym_5952.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', h_step_22317.trans (aux_le_lem_10398 aux_sym_5952 h5), hV.mono (aux_le_lem_10398 aux_sym_5952 hbound), h_step_4081, hfe,
    fun p x hx hxo h_step_4748 => ?_⟩
  have h_step_50881 : Z.AuxNs3351 S.E p := by
    have : p ∈ S.aux_sym_2671 Z := by rw [h_step_18853]; trivial
    exact this
  obtain ⟨J, hJ1, -, aux_sym_9446⟩ := mvpoly_aeval_ne_zero_lem_42 S aux_sym_5944 h_step_16860 hx hxo h_step_50881
  obtain ⟨p', hp', h_step_26413⟩ := hJ1 Φ f h_step_15663 o he.1 h_step_4748
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_step_52054 => ?_⟩
  · have h_step_44086 := mem_of_mvpoly_aeval_lem_2 hJ1 aux_sym_5944 hx he.1 hxo
    have := J.sub_mem h_step_26413 (J.nsmul_mem h_step_44086 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact aux_mem_lem_2679 hH aux_sym_446 (aux_sym_9446 _ _ this)
  · obtain ⟨σ, h_step_28405, h_step_12393⟩ := hinv s hs
    obtain ⟨w', h_step_45084, h_step_11646⟩ := mvpoly_aeval_exists_lem_2 S aux_sym_5944 h_step_16860 hx hxo h_step_50881 s
    have h_step_43393 := aeval_of_mvpoly_alg_hom_lem_4 S aux_sym_5944 (σ : Ω →ₐ[S.E] Ω) (by rw [h_step_28405]; exact h_step_45084) hfh h_step_15663
    rw [h_step_12393] at h_step_43393
    obtain ⟨v, aux_sym_6589, hvy⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hy h_step_11646
    have aux_sym_398 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_eq_of_mvpoly_lem_23 hvy (hfh l)
    obtain ⟨q, hq, h_step_53014⟩ := hJ1 Φ _ h_step_43393 o he.1 (by rw [aux_sym_398]; exact mul_ne_zero (pow_ne_zero _ aux_sym_6589) h_step_52054)
    have h0q := J.sub_mem h_step_53014 h_step_26413
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (aux_eq_zero_lem_2082 S (aux_sym_9446 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N aux_sym_6589))
    have h_step_55675 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [aux_sym_398, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N aux_sym_6589)]
    rw [← hqp, h_step_55675]
    exact hq'

end AuxNs3019.AuxNs3294
