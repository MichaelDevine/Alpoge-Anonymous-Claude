import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq6

set_option autoImplicit false
namespace AuxNs2186.AuxNs907
open MvPolynomial IntermediateField
theorem top : AuxNs2186.auxDef_6280 := fun ⟨D, aux_sym_10316, aux_sym_10990⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) aux_sym_10316), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := aux_sym_4680 F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, aux_sym_8942, m, lm, η, f, aux_sym_572, s, g⟩ := (aux_sym_10990 σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (aux_sym_9017.AuxStruct27.aux_decl_252 (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, aux_sym_4537, hx⟩ := aux_decl_232 o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := aux_decl_423 κ x fun i j => Submodule.span_mono s (a _ ((aux_sym_4537 i).2 j))
  have aux_sym_2 : ∀ i, aux_sym_283 N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) aux_sym_572 (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (aux_sym_8060 (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [aux_sym_2]
      exact (g P).1 p _ (aux_sym_4537 i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => aux_sym_2 i ▸ z i w)⟩
end AuxNs2186.AuxNs907
