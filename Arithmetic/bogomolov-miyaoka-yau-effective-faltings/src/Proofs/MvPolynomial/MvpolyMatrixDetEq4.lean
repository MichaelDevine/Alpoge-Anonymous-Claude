module
public import Proofs.Derivation.DerivationMvpolyMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix Height
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs3291

theorem eq_of_mvpoly_lem_109 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename E P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem mvpoly_eq_lem_12 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem of_mvpoly_lem_136 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : aux_sym_270 X b P) : aux_sym_270 X b (rename E P) :=
  ⟨(mvpoly_eq_lem_12 E P).le.trans h.1, (eq_of_mvpoly_lem_109 E P).le.trans h.2⟩

theorem coeff_eq_of_mvpoly_lem_65 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem aux_lem_11089 {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : aux_sym_5167.aux_sym_10678.Core.AuxNs297 κ m J t) : aux_sym_5167.aux_sym_10678.Core.AuxNs297 κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(mvpoly_eq_lem_12 E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [coeff_eq_of_mvpoly_lem_65]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem mvpoly_aeval_lem_67 {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem aux_lem_32501 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.auxDef_12480 q (x ∘ E.symm) (v ∘ E.symm)) : One.auxDef_12480 q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem of_matrix_lem_217 {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.matrixDetLogDef x V G) : One.matrixDetLogDef (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C aux_sym_9176 => ?_⟩
  have aux_sym_6395 : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [aux_sym_6395])
  refine ⟨fun q hq => aux_sym_6395 ▸ h1 q fun a => aux_lem_32501 E ?_, fun hb => aux_sym_6395 ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end AuxNs3291

open AuxNs3291 in
theorem aux_lem_6114 : AuxNs3291 := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ h_step_4656 hx hV h_step_28709 aux_sym_5952 hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨of_mvpoly_lem_136 E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ aux_sym_5952 ?_ (of_matrix_lem_217 e E hL)
  · convert aux_lem_11089 e key using 2
    funext a
    simp [E]
  · unfold aux_sym_5167.V.AuxNs391.aux_sym_343 at h_step_4656 ⊢
    rw [AlgHom.map_det] at h_step_4656 ⊢
    rw [← det_reindex_self e'] at h_step_4656
    convert h_step_4656 using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, mvpoly_aeval_lem_67]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← h_step_28709 (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← mvpoly_aeval_lem_67 E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end aux_sym_5167.V.AuxNs1303
