import Proofs.NumberField.NumberFieldPlaceDerivation2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

namespace AuxNs4631

theorem of_mvpoly_lem_327 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) {f : σ → τ}
    (hf : Function.Injective f) : aux_sym_270 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end AuxNs4631

theorem aux_sym_10969 : AuxNs4631 := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have aux_sym_1515 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [aux_sym_1515]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH aux_sym_4595 h0 => ?_⟩
  have h_step_47210 : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ h_step_47210 (AuxNs4631.of_mvpoly_lem_327 aux_sym_4595 σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end aux_sym_5167.V.AuxNs1303
