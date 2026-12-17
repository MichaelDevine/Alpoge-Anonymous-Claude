import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly12
set_option autoImplicit false

namespace AuxNs5267.Val
open IntermediateField aux_sym_10583 Submodule Function Finset
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
theorem eq_of_derivation_lem_431 (D : Fin n → Derivation k L L) (u : Fin n → L) : auxDef_7729 D u = aux_sym_6083 D u :=
  (Matrix.det_transpose _).symm
theorem prod_eq_lem_4 [CharZero k] {y z : Fin n → L} (c : AuxNs6671 k D y) (h : ∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) :
    aux_sym_6083 D z = (∏ j, z j)⁻¹ := by
  have e : ∀ a j, j ≤ a → D a (z j) = if a = j then 1 else 0 := fun a j l => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (aux_lem_3550 (D a) _ ⊤ (Set.subset_univ _) ⊥ (Set.forall_mem_image.2 fun m u => (c.dual a m).trans (if_neg (u.trans_le l).ne'))
      trivial (h j).2))).symm.trans (c.dual a j)
  rw [← eq_of_derivation_lem_431, auxDef_7729, Matrix.det_of_upperTriangular fun a j l => by rw [Matrix.of_apply, e a j l.le, if_neg (show a ≠ j from l.ne'), zero_div], ← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by rw [Matrix.of_apply, e j j le_rfl, if_pos rfl, one_div]

theorem aux_decl_367 (aux_sym_8147 : auxDef_9151) : aux_sym_672 := fun k L _ _ _ _ _ n D y cr E A r l l' l'' g s s' b hy hg hs hs' hb aux_sym_2105 s0 reg w => by
  simp only [eq_of_derivation_lem_431]
  refine aux_lem_1556 cr.tb cr.dual hy hg hs hs' hb aux_sym_2105 s0 (fun a x m => ?_) (fun j O o ne => ?_) w
  · obtain ⟨x, e⟩ := mem_one.1 (aux_lem_3550 (D a) _ E (Set.range_subset_iff.2 hy) 1 (Set.forall_mem_range.2 fun i =>
      mem_one.2 ⟨if a = i then 1 else 0, by rw [cr.dual]; split_ifs <;> rfl⟩) m (cr.tb.isAlgebraic_field.1 x))
    exact e ▸ x.2
  obtain ⟨z, hz, lt⟩ := aux_sym_8147 k L n D y cr _ A l s aux_sym_2105 (reg j) O o ne
  refine ⟨z, (prod_eq_lem_4 cr hz).trans_ne (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => (hz j).1)), ?_⟩
  rw [prod_eq_lem_4 cr hz, div_inv_eq_mul]
  exact lt

end
end AuxNs5267.Val
