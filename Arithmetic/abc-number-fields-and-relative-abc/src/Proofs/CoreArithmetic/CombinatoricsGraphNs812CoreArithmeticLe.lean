import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

theorem core_arithmetic_le_lem_5064 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏)
    (b : Bool) (x₀ : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) (l : List (ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)).eval val := by
  simp only [up, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  exact (ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010 _).1 (le_refl _)

theorem core_arithmetic_eq_lem_14046 : IsCoreArithmeticLePred200 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := core_arithmetic_le_lem_5064 T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
