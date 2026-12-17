module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Polynomial.PolyMatrixDetEq23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4812
open AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem eq_of_matrix_card_lem_3 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (aux_sym_1905 : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (aux_decl_305 h.ω aux_sym_1905).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.AuxNs457 U) :
    h.auxDef_6549 ((AuxStruct26.Sub.pow κ U).map (toF aux_sym_1905)) = h.auxDef_6549 (AuxStruct26.Sub.pow κ U) := by
  classical
  have hO : Function.Injective aux_sym_1905.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (aux_decl_305 h.ω aux_sym_1905).mulVec x p = h.ω.repr (aux_sym_1905.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, aux_decl_305, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have aux_sym_6589 : (aux_decl_305 h.ω aux_sym_1905).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (aux_decl_305 h.ω aux_sym_1905).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj aux_sym_6589
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := aux_sym_1905.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = aux_sym_1905.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have aux_sym_6395 : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact aux_sym_10642 (hG' (by rw [aux_sym_6589, Matrix.mulVec_zero]))
  have h_step_46286 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => aux_sym_6395 (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 h_step_46286
  have h_step_14939 : toF (𝔽 := L) aux_sym_1905 = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) aux_sym_1905 * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [h_step_14939, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have h_step_5657 : (AuxStruct26.Sub.pow κ U).map (toF aux_sym_1905) = AuxStruct26.Sub.pow κ' U := AuxStruct26.Sub.aux_eq_lem_240 hright U
  rw [h_step_5657, ← aux_sym_10033.AuxNs1519.aux_lem_13448, ← aux_sym_10033.AuxNs1519.aux_lem_13448,
    h.toExt.sum_eq_lem_453 _ fun _ => hU, h.toExt.sum_eq_lem_453 _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end AuxNs4812
end aux_sym_9833.Field
