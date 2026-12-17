import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.Submodule.TraceSubmoduleAlgHom2
import Proofs.Prime.AlgHomPrimeProd
import Proofs.Derivation.DerivationMvpolyMatrixEq10

set_option autoImplicit false
namespace aux_sym_9017.AuxNs4804
open Submodule Set
open scoped Pointwise

theorem card_eq_of_derivation_option_lem {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    aux_decl_357 (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * AuxNs5267.aux_sym_2504.aux_sym_211 D (Sum.elim t fun b => f (some b) / f none) :=
  (aux_sym_11030 (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (det_lem_20 (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem aux_sym_110 : aux_sym_9017.aux_sym_4376 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d aux_sym_5355 ha hm hq aux_sym_5952 hN _ hl H
  obtain ⟨C₀, h₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p k Ω _ _ _ hp f₀
  have aux_sym_7737 := AuxNs5267.aux_sym_2504.aux_sym_7737 p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : aux_sym_5458 Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * aux_sym_9497 Ω (D <| .inr ·) x * aux_sym_251 Ω x := by
    rw [aux_sym_5458, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * aux_sym_9497 Ω (D <| .inr ·) x * aux_sym_251 Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => aux_decl_357 (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases aux_sym_6643 : aux_decl_357 (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ aux_sym_6643) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, aux_sym_2418⟩ := H I aux_sym_6643
  have n0 : (x ∘ I) none ≠ 0 := aux_ne_zero_lem_131 (fun a => D (.inr a)) (x ∘ I) aux_sym_6643
  have aux_sym_8790 := card_eq_of_derivation_option_lem (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', aux_sym_2158⟩ := aux_sym_7737 _ hC (right_ne_zero_of_mul fun z => aux_sym_6643 (aux_sym_8790.trans z))
  have aux_sym_8863 : ∀ i, x i ∈ aux_sym_251 Ω x := fun i => subset_span ⟨i, rfl⟩
  have aux_sym_1771 := aux_sym_5355.cert
  rw [add_assoc] at aux_sym_1771
  exact aux_sym_216 hC'.lin (AuxNs5267.aux_sym_2504.aux_sym_4646 h₀ hC') hC.lin (top (AuxNs5267.aux_sym_2504.aux_sym_4646 h₀ hC)) aux_sym_2158 aux_sym_1771 ha hm eq aux_sym_5952 hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => aux_sym_8863 _) (aux_sym_8863 i)
    (subset_span ⟨I, rfl⟩) aux_sym_8790 lt md' P0 hP aux_sym_2418
end aux_sym_9017.AuxNs4804
