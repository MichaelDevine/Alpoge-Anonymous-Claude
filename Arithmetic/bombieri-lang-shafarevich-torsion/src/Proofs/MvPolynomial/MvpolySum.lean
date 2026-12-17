import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.MvPolynomial.MvpolySubmoduleRingHomEq3

set_option autoImplicit false
namespace aux_sym_4033.aux_sym_7037
open MvPolynomial

theorem aux_lem_21831 : mvpolyRingHomDef_3 := by
  intro n d N A _
  refine ⟨fun y => ⟨aux_sym_6541.hom _, fun h k _ φ x _ hx => _root_.funext fun i => aux_sym_6541.aux_sym_256 φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : aux_decl_791 (φ ∘ y) = map φ (aux_decl_791 y) := by
      simp only [aux_decl_791, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, mvpolyOptionSumDef (φ ∘ y) i j = map φ (mvpolyOptionSumDef y i j) := fun i j => by
      simp only [mvpolyOptionSumDef, map_sum, map_mul, map_prod, map_C, aux_sym_6541.opt, Function.comp_apply]
    have aux_sym_7858 : ∀ i, (X i ^ N = ∑ j, mvpolyOptionSumDef (φ ∘ y) i j * pderiv j (aux_decl_791 (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, mvpolyOptionSumDef y i j * pderiv j (aux_decl_791 y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (aux_sym_7858 i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((aux_sym_7858 i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := aux_sym_6541.aux_sym_198 hF
    choose b hb using fun i j => aux_sym_6541.aux_decl_80 (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end aux_sym_4033.aux_sym_7037
