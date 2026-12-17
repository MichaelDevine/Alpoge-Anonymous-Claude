import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap22

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial aux_sym_4033

theorem aux_lem_20443 : aux_sym_4033.derivationMvpolyMatrixDef_4 → idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → matrixIdealRingHomDef_3 → matrixIdealRingHomDef_2 → auxDef_14201 → submoduleRingHomDef := by
  intro aux_sym_6682 aux_sym_6198 gb fb mv aux_sym_9701 aux_sym_10448 N n d a b K J _ _ G ⟨aux_sym_425, aux_sym_4680, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, aux_sym_755⟩ := (gb N K J G).2.2.2 L φ
    have e2 : aux_decl_279 (gen (aux_sym_10091 φ G)) = (aux_decl_279 (gen G)).map (map (algebraMap K L)) := (congrArg aux_decl_279 e1).trans (fb N K L (gen G)).2.1
    have aux_sym_2616 := (fb N K L (aux_decl_279 (gen G))).2.2
    refine ⟨aux_sym_755 n d a b aux_sym_425, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((aux_sym_6198 N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 aux_sym_4680
    · rw [e2]
      exact MvpolySubmoduleNs12.aux_decl_292 aux_sym_2616 lin
    · rw [e2]
      exact MvpolySubmoduleNs12.aux_sym_251 aux_sym_2616 top
  · obtain ⟨-, -, -, aux_sym_3185, aux_sym_8362, -, -, aux_sym_9427, -⟩ := mv N K (gen G) g
    obtain ⟨-, aux_sym_1112, -, -, -, -, -, -, aux_sym_5558⟩ := mv N K (aux_decl_279 (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← aux_sym_8362 J G]
      exact (Submodule.span_span_of_tower K (aux_sym_123 N K) _).symm.trans
        ((congrArg (fun S : Submodule K (aux_sym_123 N K) => Submodule.span (aux_sym_123 N K) (S : Set (aux_sym_123 N K))) e).trans (Submodule.span_span_of_tower K (aux_sym_123 N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (aux_sym_6682 N K (G j)).2.2.1 g.val d (aux_sym_425.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := aux_sym_425.2.2
    obtain ⟨e', γ', c', -⟩ := (aux_sym_9701 N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (aux_sym_10448 N _ K J J G G' g e1).2 aux_sym_425.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact aux_sym_9427 aux_sym_4680
    · rw [e1, aux_sym_3185]
      exact aux_sym_5558 (aux_sym_6198 N K (gen G)).2.1 lin
    · rw [e1, aux_sym_3185, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(aux_sym_6682 N K f).2.1, Units.inv_mul, (aux_sym_6682 N K f).1]
      have r := top _ ((aux_sym_1112 _).1 (e2.symm ▸ m)) ((aux_sym_6682 N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : aux_sym_123 N K →ₐ[K] aux_sym_123 N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end aux_sym_7646
