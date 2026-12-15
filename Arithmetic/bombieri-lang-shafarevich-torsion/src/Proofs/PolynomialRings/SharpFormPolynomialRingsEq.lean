module
public import Proofs.AbelianHeights.SharpFormMatrixLinearValues

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

namespace PolynomialRingsNs1108

theorem polynomial_rings_eq_of_mvpoly_poly_lem_498 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename E P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem tot_deg_eq_of_mvpoly_poly_lem_6 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_366 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X b (rename E P) :=
  ⟨(tot_deg_eq_of_mvpoly_poly_lem_6 E P).le.trans h.1, (polynomial_rings_eq_of_mvpoly_poly_lem_498 E P).le.trans h.2⟩

theorem coeff_eq_of_mvpoly_poly_lem_324 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem polynomial_rings_prop_lem_682 {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : Arithmetic2.WittSubspaceWeightNs10.Core.MatrixLinearNs100 κ m J t) : Arithmetic2.WittSubspaceWeightNs10.Core.MatrixLinearNs100 κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(tot_deg_eq_of_mvpoly_poly_lem_6 E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [coeff_eq_of_mvpoly_poly_lem_324]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem deriv_eq_of_mvpoly_poly_lem_190 {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem polynomial_rings_prop_lem_1988 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.IsIdealNormIdealMatrixExistsPred q (x ∘ E.symm) (v ∘ E.symm)) : One.IsIdealNormIdealMatrixExistsPred q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem polynomial_rings_prop_of_matrix_lem_26 {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.IsInfPlaceFinPlaceFinrankExistsPred4 x V G) : One.IsInfPlaceFinPlaceFinrankExistsPred4 (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C val_fld_5594 => ?_⟩
  have diff_det_eq_of_matrix_lem_6 : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [diff_det_eq_of_matrix_lem_6])
  refine ⟨fun q hq => diff_det_eq_of_matrix_lem_6 ▸ h1 q fun a => polynomial_rings_prop_lem_1988 E ?_, fun hb => diff_det_eq_of_matrix_lem_6 ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end PolynomialRingsNs1108

open PolynomialRingsNs1108 in
theorem polynomial_rings_eq_lem_1308 : PolynomialRingsNs1108 := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ h_step_hyp_5298 hx hV h_ne_hyp_236 matrix_eq_zero_lem_168 hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_366 E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ matrix_eq_zero_lem_168 ?_ (polynomial_rings_prop_of_matrix_lem_26 e E hL)
  · convert polynomial_rings_prop_lem_682 e key using 2
    funext a
    simp [E]
  · unfold Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef at h_step_hyp_5298 ⊢
    rw [AlgHom.map_det] at h_step_hyp_5298 ⊢
    rw [← det_reindex_self e'] at h_step_hyp_5298
    convert h_step_hyp_5298 using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, deriv_eq_of_mvpoly_poly_lem_190]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← h_ne_hyp_236 (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← deriv_eq_of_mvpoly_poly_lem_190 E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end Arithmetic2.V.SharpForm
