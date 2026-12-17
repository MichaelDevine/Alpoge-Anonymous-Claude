import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs3427
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_4729 aux_sym_4729.K
open aux_sym_4729.aux_sym_3388 (aux_lem_30134 aux_lem_25768)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : AuxStruct54}
theorem aux_decl_296 (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem aux_le_lem_6233 {κ : Type} [DecidableEq κ] (s : aux_sym_2788 D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], aux_decl_296]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], aux_eq_zero_lem_1359]
    exact Int.natCast_nonneg R
theorem aux_lem_9167 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) (a : aux_sym_2788 D R) (b : aux_sym_2788 D' R) : aux_sym_2788 E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show aux_sym_297 e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [aux_sym_297]))] at this
    rw [← aux_decl_296, this]
    have u := aux_le_lem_6233 (aux_lem_30134 a l) (e.injective.comp Sum.inl_injective) k
    have v := aux_le_lem_6233 (aux_lem_30134 b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [aux_sym_2902.aux_sym_3452, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change aux_sym_1701 _ (E.y₀ y.1)
    rw [h.2.2, aux_sym_297, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [aux_lem_25768 a.2.2 l (i, ()), aux_lem_25768 b.2.2 l (i, ())]
end AuxNs5875.AuxNs3427
