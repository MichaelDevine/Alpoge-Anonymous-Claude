import Proofs.WittSubspace.SharpFormWittSubspacePred8

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)

namespace PolynomialRingsNs1578

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) {f : σ → τ}
    (hf : Function.Injective f) : ConvexMeasurePermNs X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end PolynomialRingsNs1578

theorem polynomial_rings_eq_lem_7408 : PolynomialRingsNs1578 := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have zmodDef_48 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [zmodDef_48]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH polynomial_rings_eq_of_mvpoly_poly_lem_560 h0 => ?_⟩
  have h_lt_hyp_1960 : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ h_lt_hyp_1960 (PolynomialRingsNs1578.polynomial_rings_prop_of_mvpoly_poly_lem_816 polynomial_rings_eq_of_mvpoly_poly_lem_560 σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end Arithmetic2.V.SharpForm
