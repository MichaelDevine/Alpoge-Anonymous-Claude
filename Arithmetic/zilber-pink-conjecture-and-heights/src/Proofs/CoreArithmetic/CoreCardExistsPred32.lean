module
public import Proofs.CoreArithmetic.Arithmetic2Mono

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core
open Arithmetic2

def IsCardExistsPred32 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, PolynomialRingsNs32 ι κ φ n s k J₀ Q

theorem core_arithmetic_eq_lem_12624 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) : IsCardExistsPred32 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end Arithmetic2.WittSubspaceWeightNs10.Core
