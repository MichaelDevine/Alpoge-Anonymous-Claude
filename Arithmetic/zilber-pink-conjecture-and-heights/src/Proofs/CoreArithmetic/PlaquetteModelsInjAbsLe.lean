module
public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcardPart2
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2
import Proofs.CoreArithmetic.PlaceRenamePart2
import Proofs.CombinatoricsGraph.PlaquetteModelsCoreArithmeticLePart3
import Proofs.CombinatoricsGraph.PlaquetteModelsSum272

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

theorem inj_abs_le_lem_2 : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BitHypercube T × Fin B × Fin π → Fin b → F) → BitHypercube T × Fin B × Fin π → BitHypercube T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | matrixDef_726 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, matrixDef_726 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → matrixDef_726 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (BitHypercube T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → ConvexMeasureNs1494,
        TensorLiouvilleNs180 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BitHypercube T × Fin B × Fin π | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BitHypercube T × Fin B × Fin π, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, h⟩ := abs_le_lem_1828
  exact Place.inj_abs_le_lem (c₁ := c₁) h

theorem core_arithmetic_eq_lem_21194 {T' l T : ℕ} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Q : Type) [Fintype Q] (S : BitHypercube l → Prop) :
    IsTensorLiouvilleEqPred28 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BitHypercube T → BitHypercube l × Q ⊕ Q × {j // S j} → F =>
      propIndicator (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  exact core_arithmetic_eq_lem_17916 ε Q S

end
end PlacedTensorLiouville.PlaquetteModels
