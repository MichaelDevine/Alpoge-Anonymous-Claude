import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.MatrixLinearNs682ProdLe6
import Proofs.MatrixLinear.MatrixLinearNs2870MatrixLinear8
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1962.C
open Set UniformPoints2.C
theorem artin_galois_eq_lem_2904 : UniformPoints2.C.IsPolynomialRingsExistsPred360 := by
  intro F K _ _ _ _ fg σ _ _ y D polynomial_rings_iff_lem_218 ι κ _ Θ b f m h
  obtain ⟨Z₀, IsConvexMeasureExistsPred82⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := UniformBounds.MatrixLinearNs2870.matrixLinearDef_8 (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => UniformBounds.MatrixLinearNs682.val_prod_le_lem_6 O s) (fun u => ∀ A, u.1 ⊆ A → CoreArithmeticNs966 D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * matrix_det_prod_eq_lem_42 D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), polynomial_rings_le_lem_1128,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (polynomial_rings_le_lem_1056 i).1) (range_subset_iff.2 fun i => (polynomial_rings_le_lem_1056 i).2)) (image_subset_iff.2 polynomial_rings_exists_lem_148))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (IsConvexMeasureExistsPred82.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end UniformPoints2.ArtinGaloisNs1962.C
