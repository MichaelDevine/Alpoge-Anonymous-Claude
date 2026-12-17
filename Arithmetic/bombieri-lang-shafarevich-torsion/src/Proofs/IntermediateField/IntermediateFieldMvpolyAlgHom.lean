import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepLe
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep3
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom4
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule9
import Proofs.IntermediateField.IntermediateFieldMvpolyPrime
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138)
variable {κ : Type} [Field κ]

theorem aux_lem_5582 : auxDef_309 := fun aux_sym_1175 aux_sym_2918 κ _ _ _ f d2 T O E aux_sym_10448 hE aux_sym_9634 aux_sym_10535 hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, aux_eq_lem_8020]
    exact (aux_sym_1175.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => aux_sym_10535 ⟨aux_sym_9634, fun E' _ d =>
      ⟨E, 0, ⟨hE, aux_sym_9634, k + 1, k.succ_pos, h⟩, by rwa [aux_sym_328.aux_eq_lem_5227, aux_sym_328.aux_sym_3247]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).mvpoly_eq_lem_14 aux_sym_9634).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).mvpoly_eq_lem_14 aux_sym_9634).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).aux_lem_10327 aux_sym_9634.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.aux_eq_lem_5288, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, aux_sym_9577, aux_sym_8300, aux_sym_2268⟩ := aux_ne_zero_lem_193 aux_sym_10448 hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (aux_sym_7951 κ 2) (aux_sym_2504 κ)
  have aux_sym_8463 : Transcendental κ (aux_sym_53 A B) := fun h => by
    obtain ⟨a, z⟩ := alg_hom_eq_lem_367 h
    refine aux_sym_2268 a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 aux_sym_9577)).1 ((IsScalarTower.algebraMap_apply κ (aux_sym_7951 κ 2) (aux_sym_2504 κ) a).symm.trans z)).symm
  have aux_sym_3783 : aux_sym_7579 κ ≤ adjoin κ (aux_sym_138 fun i : Fin (2 + 1) => algebraMap (aux_sym_7951 κ 2) (aux_sym_2504 κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact of_alg_hom_lem_16 (AlgebraicClosure (aux_sym_2504 κ)) aux_sym_1175 aux_sym_2918 d2 hA hB aux_sym_8463 (aux_lem_20028 (IsScalarTower.toAlgHom κ (aux_sym_2504 κ) (AlgebraicClosure (aux_sym_2504 κ)))
    (of_intermediate_field_lem_26 aux_sym_10448.lt aux_sym_10448.aux_sym_9845 (fun a m => aux_lem_6755 _ a fun i => aux_sym_3783 (m i)) aux_sym_8300 (aux_sym_10448.pull _ _ aux_sym_8300) aux_sym_8463))

theorem aux_lem_32539 : auxDef_5049 := aux_lem_18075 aux_sym_3735

end aux_sym_10004.AuxNs3998
