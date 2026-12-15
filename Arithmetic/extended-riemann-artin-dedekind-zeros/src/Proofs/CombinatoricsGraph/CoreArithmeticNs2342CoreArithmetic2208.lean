module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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
  by_cases hs : s = 0 <;> simp [CoreArithmeticNs1872.det_eq_lem_278, CoreArithmeticNs1872.coreArithmeticDef_1086, coreArithmeticDef_66, hs]

def PolynomialRingsNs2126 (x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) : Prop :=
  ∀ g (p : BitHypercube (𝓛.l + 1) × 𝓛.coreArithmeticDef_1170), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma combinatorics_graph_eq_lem_2478 (g : BitHypercube 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma combinatorics_graph_iff_lem_246 {n : ℕ} (j : BitHypercube (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma core_arithmetic_iff_lem_584 (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) : PolynomialRingsNs2126 (coreArithmeticDef_66 δ xl matrixLinearDef_1328) ↔ xl = matrixLinearDef_1328 := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [coreArithmeticDef_66, combinatorics_graph_eq_lem_2478, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, combinatorics_graph_iff_lem_246] using this
  · rintro rfl g p
    simp [coreArithmeticDef_66, combinatorics_graph_eq_lem_2478, combinatorics_graph_iff_lem_246]

lemma core_arithmetic_eq_lem_9046 : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ (card 𝓛.CoreArithmeticNs226) fun x : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F => propIndicator (PolynomialRingsNs2126 x) := by
  let _ : Val := Val.witt_subspace_exists_lem_2
  have h := prod_eq_lem_326 (T := 𝓛.T) (ι := 𝓛.CoreArithmeticNs226) <| card_eq_lem_458 (J := BitHypercube (𝓛.l + 1) × 𝓛.coreArithmeticDef_1170) fun p =>
    tensor_liouville_eq_lem_718 (f := fun y : BitHypercube 𝓛.T × 𝓛.CoreArithmeticNs226 → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) fun a b _ => a = b
  refine tensor_liouville_eq_lem_310 h ?_ fun x => ?_
  · simp only [CoreArithmeticNs1872.CoreArithmeticNs226, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [prod_eq_lem_438]; exact core_arithmetic_eq_lem_7614 (by simp [PolynomialRingsNs2126])

lemma core_arithmetic_eq_lem_13664 {T s h₀ : ℕ} {ι : Type} {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (H : @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ s Θ) :
    @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.witt_subspace_exists_lem_2
  have h := tensor_liouville_eq_of_sum_lem_2 (B := Fin h₀) (tensor_liouville_eq_lem_668 (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine tensor_liouville_eq_lem_310 h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma core_arithmetic_eq_lem_21226 {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ℤ}
    (H : @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ s α fun i x => (Ψ i x : ConvexMeasureNs1494)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrix_linear_prop_lem_860)
    (hy : 10 * (h₀ + card 𝓛.CoreArithmeticNs226 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y U ∧ ∀ i, ∃ δ : coreArithmeticDef_2208 𝓛, ∀ xl matrixLinearDef_1328, U (coreArithmeticDef_66 δ xl matrixLinearDef_1328) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * propIndicator (xl = matrixLinearDef_1328) + Ψ i (coreArithmeticDef_66 δ xl matrixLinearDef_1328) : ℤ) : ConvexMeasureNs1494) := by
  let _ : Val := Val.witt_subspace_exists_lem_2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := BitHypercube (𝓛.l + 1) × Fin 𝓛.matrix_linear_prop_lem_860)
    (hD.trans (by simpa using hα))
  let f : (𝓛.CoreArithmeticNs226 → F) → D ⊕ 𝓛.CoreArithmeticNs226 → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, LinearRecurrenceNs152 (f · j) := by rintro (a | p) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_lem_414 (core_arithmetic_eq_lem_13664 (h₀ := h₀) core_arithmetic_eq_lem_9046) (tensor_liouville_eq_lem_668 hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl matrixLinearDef_1328 => ?_⟩
  have core_arithmetic_prop_lem_2620 : (fun g => f (coreArithmeticDef_66 (fun g => Function.extend e (d i g) 0) xl matrixLinearDef_1328 g)) =
      fun g => Sum.elim (d i g) (coreArithmeticDef_66 (fun g => Function.extend e (d i g) 0) xl matrixLinearDef_1328 g) := by
    funext g a; rcases a with a | p
    · simp [f, coreArithmeticDef_66, e.injective.extend_apply]
    · rfl
  simp only [core_arithmetic_prop_lem_2620, hd, core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_584 _ xl matrixLinearDef_1328)]
  by_cases h : xl = matrixLinearDef_1328 <;> simp [h]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2342
