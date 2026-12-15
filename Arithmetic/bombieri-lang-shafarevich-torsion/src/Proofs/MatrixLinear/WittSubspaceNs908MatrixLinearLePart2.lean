import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound polynomialRingsDef_150 polynomialRingsDef_592 absDef_130 wittDef wittSubspaceDef_96 MatrixLinearNs1910)

namespace MatrixLinearNs2436

theorem matrix_linear_le_of_prime_lem_14 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end MatrixLinearNs2436

theorem matrix_linear_eq_zero_lem_1704 : MatrixLinearNs2436 := by
  intro h_step_hyp_8100 h_step_hyp_52572 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_norm_le_hyp_160 h_step_hyp_14332
  have key : ∀ j ≤ s, ∀ F ∈ submoduleMvpolyPolyDef_8 p n k ρ u g τ γ j,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (fun l => m ^ ackermannBound n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_step_hyp_34084⟩ := h_step_hyp_8100 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_step_hyp_52572 ι s n k hn τ p (MatrixLinearNs1910 n k γ j) b hle m z' h_norm_le_hyp_160
        (h_step_hyp_14332 _ (MatrixLinearNs2436.matrix_linear_le_of_prime_lem_14 p _ n (polynomialRingsDef_150 k) _ _ _ _ (by omega : j + 1 ≤ s) h_step_hyp_34084))
  exact key s le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
