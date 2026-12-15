module
public import Proofs.WittSubspace.CurvesDefsBase
public import Proofs.CoreArithmetic.CoreArithmeticNs2000CoreArithmeticNs336
public import Proofs.WittSubspace.Local2InfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
open NumberField Module Polynomial IntermediateField Arithmetic2.V AbcStatement Corollaries.Curves

def InfPlaceFinPlaceStruct4 : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : CoreArithmeticNs62 L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    ConvexMeasurePermNs D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def IsWittSubspaceExistsPred264 : Prop := WittSubspaceStruct124 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))
    (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (h_step_hyp_6744 : M → Finset P.L)
    (h_step_hyp_29174 h_step_hyp_61210 : Finset K), (∀ i, ∀ u ∈ h_step_hyp_6744 i, u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0) → (∀ u ∈ h_step_hyp_61210, 𝓑.D u ≠ 0) → ∃ Ξ h_step_hyp_16826 : M → Finset P.L,
      CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ ∧ CoreArithmeticNs3920 (P.pd ∘ Sum.inr) h_step_hyp_16826 ∧
      (∀ i, h_step_hyp_6744 i ∪ (h_step_hyp_29174 ∪ h_step_hyp_61210).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_step_hyp_16826 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_hyp_16826 i) ∧
      ∀ i ∉ insert o (Set.range j), artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ Ξ i

def IsWittSubspaceEqPred1178 : Prop := IsWittSubspaceExistsPred264 → InfPlaceFinPlaceStruct4 → CoreArithmeticNs336 → CoreArithmeticNs3978 → CoreArithmeticNs2608 → SumStruct96 →
  Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.InfPlaceFinPlaceLogStruct4 → IsWittSubspaceEqPred764

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
