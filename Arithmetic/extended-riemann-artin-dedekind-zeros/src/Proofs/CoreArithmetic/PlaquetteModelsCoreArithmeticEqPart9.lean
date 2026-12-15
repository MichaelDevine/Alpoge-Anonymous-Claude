module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2664Part2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma core_arithmetic_eq_lem_16572 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : LinearRecurrenceNs152 f) (hg : ∀ i, LinearRecurrenceNs152 (g · i)) :
    LinearRecurrenceNs152 fun x => f (g x) := by
  obtain ⟨i, φ, hφ⟩ := hf
  obtain ⟨j, ψ, hψ⟩ := hg i
  exact ⟨j, φ ∘ ψ, fun x => (hφ _).trans (congrArg φ (hψ x))⟩

lemma CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ s α Φ) :
    CoreArithmeticNs1730 s α Φ :=
  CoreArithmeticNs1730.lift' (V := Val.witt_subspace_exists_lem_2) (fun t => Empty.elim t) H

lemma sum_le_lem_1158 {D T m : ℕ} {A : Type} [Fintype A] {f : (BitHypercube T → A → F) → ConvexMeasureNs1494}
    (hf : ∀ u, norm_integral_eq_of_measurable_lem D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm_integral_eq_of_measurable_lem D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  have hc : card (BitHypercube T → A → F) ≤ 2 ^ (card A * 2 ^ T) := by
    simp [ZMod.card, ← pow_mul]
  have := sum_le_lem_386 hc hf
  rwa [← add_mul, add_comm] at this

def coreArithmeticDef_1798 (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma core_arithmetic_eq_lem_1764 {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (propIndicator (a = b) : ConvexMeasureNs1494) = propIndicator ((coreArithmeticDef_1798 X S S' a).1 = (coreArithmeticDef_1798 X S S' b).1) *
      propIndicator ((coreArithmeticDef_1798 X S S' a).2 = (coreArithmeticDef_1798 X S S' b).2) := by
  rw [tensor_liouville_eq_zero_lem_10, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]

lemma core_arithmetic_eq_lem_22734 [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    IsTensorLiouvilleEqPred28 (card S) 0 fun x : BitHypercube T → κ → F => propIndicator ((fun g s => x g (l s)) = fun g s => x g (r s)) := by
  have hp : TensorLiouvilleNs122 (card S * 1) fun y : κ → F => propIndicator (∀ s, y (l s) = y (r s)) :=
    card_eq_lem_458 fun s => tensor_liouville_eq_lem_718 ⟨l s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩
      fun a b _ => a = b
  exact (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (T := T) (I := Unit) hp).mono (by simp) le_rfl fun _ x => by
    simp [prod_eq_lem_438, funext_iff]

namespace CoreArithmeticNs1732
variable {MatrixLinearNs718 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → ConvexMeasureNs1494}

lemma IsWittSubspaceLtPred2 (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (T' : Type) [Fintype T'] :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * propIndicator (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * propIndicator (a.2 = b.2) := by
  have H' := (CoreArithmeticNs1732.sum_eq_lem_44 (A := Unit) (m := 0) (T' := T') H (fun _ a b _ => propIndicator (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) fun _ _ _ => by simpa using convex_measure_le_lem_1518 _).core_arithmetic_eq_lem_242 (Equiv.prodComm T T')
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma core_arithmetic_eq_lem_140 (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (r : Z' → Z) {M : Z' → ConvexMeasureNs1494} (hM : ∀ z, TensorLiouvilleNs178 (M z)) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z := by
  have H' := (CoreArithmeticNs1732.sum_eq_lem_44 (A := Unit) (m := 0) (T' := Unit) H (fun z _ _ _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).tensor_liouville_eq_lem) fun z _ _ => by simpa using (hM z).abs_le_lem_2132).core_arithmetic_eq_lem_242 (Equiv.punitProd T).symm
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end CoreArithmeticNs1732

end
end PlacedTensorLiouville.PlaquetteModels
