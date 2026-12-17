import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom16
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem17
set_option autoImplicit false

namespace AuxNs2186.AuxNs1296.C
open Set aux_sym_9017 IntermediateField Classical
theorem aux_sym_3427 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) : AuxNs2186.C.finsetDef_190 := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, aux_sym_4369⟩ := aux_sym_4978 k K fg σ O u i d
    obtain ⟨θ, χ, top, aux_sym_4369⟩ := aux_sym_4369 un
    obtain ⟨D, f, -⟩ := (aux_sym_7649 k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := aux_sym_1466 k K fg σ O u i d
    obtain ⟨η, m, aux_sym_5862⟩ := aux_sym_4930 O top
    obtain ⟨A, s, hA⟩ := aux_sym_940 d o f aux_sym_4369 top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace aux_sym_5862 : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => aux_sym_5862 S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => aux_sym_4050 k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (aux_sym_5862 _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (aux_sym_1466 k K fg σ U w e q).1.2
      exact (aux_sym_5353 k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (aux_sym_5862 _ Algebra.subset_adjoin)
        (fun b y => ⟨aux_sym_60 o' l b y, aux_sym_4457 (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => aux_sym_403 (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (aux_sym_4978 k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J aux_sym_5952 using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := AuxNs1754.aux_sym_2698 d a0 v
    rwa [aux_sym_9226 (w := fun j => x (J j) / x c) aux_sym_5952] at this
end AuxNs2186.AuxNs1296.C
