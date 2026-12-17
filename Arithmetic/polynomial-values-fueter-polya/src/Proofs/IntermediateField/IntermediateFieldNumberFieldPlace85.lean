module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86
public import Proofs.General.Sum9
public import Proofs.NumberField.NumberFieldPlacePoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_5258
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

def numberFieldPlaceDerivationDef : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : AuxStruct13 L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    aux_sym_270 D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def finsetDef_377 : Prop := auxDef_5929 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ 𝓑 : AuxNs143 k K, 𝓑.auxDef_101 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))
    (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (h_step_5891 : M → Finset P.L)
    (h_step_25781 h_step_54160 : Finset K), (∀ i, ∀ u ∈ h_step_5891 i, u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_step_25781, 𝓑.D u ≠ 0) → (∀ u ∈ h_step_54160, 𝓑.D u ≠ 0) → ∃ Ξ h_step_14826 : M → Finset P.L,
      AuxNs6727 (P.pd ∘ Sum.inr) Ξ ∧ AuxNs6727 (P.pd ∘ Sum.inr) h_step_14826 ∧
      (∀ i, h_step_5891 i ∪ (h_step_25781 ∪ h_step_54160).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_step_14826 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_14826 i) ∧
      ∀ i ∉ insert o (Set.range j), aux_sym_177 P j o a₀ a₁ i ∈ Ξ i

def auxDef_10330 : Prop := finsetDef_377 → numberFieldPlaceDerivationDef → AuxNs655 → AuxNs6843 → AuxNs4453 → sumDef_142 →
  aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceLogDef_8 → auxDef_6527

end aux_sym_5167.aux_sym_9420.aux_sym_5258
