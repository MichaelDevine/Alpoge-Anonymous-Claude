module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs3723

theorem aux_sym_10023 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : aux_sym_388 g H) : aux_sym_388 g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : aux_sym_388 g H) :
    aux_sym_388 g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end AuxNs3723

open AuxNs3723 in
theorem aux_lem_31410 : AuxNs3723 := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, aux_sym_6714 hg (aux_sym_10023 (Option.map_injective he) h_step_53716), ?_⟩
  · exact fun h => h_step_8519 (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have h_step_55675 : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, h_step_55675]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, h_step_39941, map_zero] at h
    exact h.symm

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
