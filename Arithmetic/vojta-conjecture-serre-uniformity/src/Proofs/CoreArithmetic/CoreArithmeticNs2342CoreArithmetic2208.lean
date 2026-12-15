module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
variable {𝓛 : CoreArithmeticNs1872}

abbrev coreArithmeticDef_2208 (𝓛 : CoreArithmeticNs1872) := BitHypercube 𝓛.T → BitHypercube (𝓛.l + 1) × Fin 𝓛.matrix_linear_prop_lem_860 → F

def coreArithmeticDef_66 (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else matrixLinearDef_1328) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def IsCombinatoricsGraphIffPred16 (δ : coreArithmeticDef_2208 𝓛) (a : BitHypercube 𝓛.T × Fin 𝓛.matrix_linear_prop_lem_860) : ArtinGaloisJoinNs (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma core_arithmetic_eq_zero_lem_44 (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : (fun a => 𝓛.coreArithmeticDef_1086 (coreArithmeticDef_66 δ xl matrixLinearDef_1328) (a.1, .inr a.2)) = IsCombinatoricsGraphIffPred16 δ := rfl

lemma core_arithmetic_eq_zero_lem_28 (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) (s : F) : 𝓛.det_eq_lem_278 s (coreArithmeticDef_66 δ xl matrixLinearDef_1328) = if s = 0 then xl else matrixLinearDef_1328 := by
  funext g p
  simp [CoreArithmeticNs1872.det_eq_lem_278, CoreArithmeticNs1872.coreArithmeticDef_1086, coreArithmeticDef_66]

def PolynomialRingsNs2126 (x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) : Prop :=
  ∀ g (p : BitHypercube (𝓛.l + 1) × 𝓛.coreArithmeticDef_1170), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma core_arithmetic_iff_lem_584 (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : PolynomialRingsNs2126 (coreArithmeticDef_66 δ xl matrixLinearDef_1328) ↔ xl = matrixLinearDef_1328 := by
  have ht : ∀ j : BitHypercube (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : BitHypercube (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [coreArithmeticDef_66, ht] using this
  · rintro rfl g p
    simp [coreArithmeticDef_66, ht]

lemma core_arithmetic_eq_lem_9046 : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ (card 𝓛.CoreArithmeticNs226) fun x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F => propIndicator (PolynomialRingsNs2126 x) := by
  let _ := Val.witt_subspace_exists_lem_2
  refine tensor_liouville_eq_lem_310 (prod_eq_lem_326 (card_eq_lem_458 fun p : BitHypercube (𝓛.l + 1) × 𝓛.coreArithmeticDef_1170 =>
    tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (0, (p.1, .inl p.2))) (LinearRecurrenceNs152.polynomialRingsDef_42 (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (LinearRecurrenceNs152.polynomialRingsDef_42 (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_eq_lem_438, add_zero, PolynomialRingsNs2126]

lemma core_arithmetic_eq_lem_13664 {T s h₀ : ℕ} {ι : Type} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ s Θ) :
    @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.witt_subspace_exists_lem_2
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (B := Fin h₀) (tensor_liouville_eq_lem_668 (f := fun x i => x (.inl i)) H fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma core_arithmetic_eq_lem_21226 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ℤ}
    (H : @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ s α fun i x => (Ψ i x : ConvexMeasureNs1494)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrix_linear_prop_lem_860)
    (hy : 10 * (h₀ + card 𝓛.CoreArithmeticNs226 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y U ∧ ∀ i, ∃ δ : coreArithmeticDef_2208 𝓛, ∀ xl matrixLinearDef_1328, U (coreArithmeticDef_66 δ xl matrixLinearDef_1328) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * propIndicator (xl = matrixLinearDef_1328) + Ψ i (coreArithmeticDef_66 δ xl matrixLinearDef_1328) : ℤ) : ConvexMeasureNs1494) := by
  let _ := Val.witt_subspace_exists_lem_2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := BitHypercube (𝓛.l + 1) × Fin 𝓛.matrix_linear_prop_lem_860)
    (by simpa using hD.trans hα)
  have h_eq_hyp_9108 := tensor_liouville_eq_lem_668 (f := fun x : 𝓛.CoreArithmeticNs226 → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_lem_414 (core_arithmetic_eq_lem_13664 (h₀ := h₀) core_arithmetic_eq_lem_9046) h_eq_hyp_9108) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl matrixLinearDef_1328 => ?_⟩⟩
  have e : ∀ g a, coreArithmeticDef_66 (fun g => Function.extend em (d i g) 0) xl matrixLinearDef_1328 g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, core_arithmetic_iff_lem_584]
  by_cases q : xl = matrixLinearDef_1328 <;> simp [q]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
