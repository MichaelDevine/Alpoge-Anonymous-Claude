import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

variable {g₁ r₁ g r : ℕ}

def coreArithmeticDef_2812 (g₁ r₁ g r : ℕ) : artinGaloisDef_1040 (g₁ + r₁) ⊕ artinGaloisDef_1040 (g + r) ≃ artinGaloisDef_1040 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g₁ r₁ g r).sumCongr (convex_measure_eq_lem_4402 g₁ r₁ g r))

theorem core_arithmetic_eq_lem_20324 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) :
    matrixLinearDef_806 A B = reindex (coreArithmeticDef_2812 g₁ r₁ g r) (coreArithmeticDef_2812 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem core_arithmetic_eq_lem_15326 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) (u v) :
    matrixLinearDef_806 A B (coreArithmeticDef_2812 g₁ r₁ g r u) (coreArithmeticDef_2812 g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [core_arithmetic_eq_lem_20324, reindex_apply]

theorem core_arithmetic_eq_lem_594 (a : Fin (g₁ + r₁)) : coreArithmeticDef_2812 g₁ r₁ g r (.inl (.inl a)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl a)) := by
  simp [coreArithmeticDef_2812, Equiv.sumSumSumComm]
theorem core_arithmetic_eq_lem_20332 (a : Fin (g₁ + r₁)) : coreArithmeticDef_2812 g₁ r₁ g r (.inl (.inr a)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl a)) := by
  simp [coreArithmeticDef_2812, Equiv.sumSumSumComm]
theorem core_arithmetic_eq_lem_5570 (b : Fin (g + r)) : coreArithmeticDef_2812 g₁ r₁ g r (.inr (.inl b)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr b)) := by
  simp [coreArithmeticDef_2812, Equiv.sumSumSumComm]
theorem core_arithmetic_eq_lem_4994 (b : Fin (g + r)) : coreArithmeticDef_2812 g₁ r₁ g r (.inr (.inr b)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr b)) := by
  simp [coreArithmeticDef_2812, Equiv.sumSumSumComm]

theorem core_arithmetic_eq_lem_15854 {R : Type} [Semiring R] (A A' : AbelianHeightsNs14 (g₁ + r₁) R) (B B' : AbelianHeightsNs14 (g + r) R) :
    matrixLinearDef_806 A B * matrixLinearDef_806 A' B' = matrixLinearDef_806 (A * A') (B * B') := by
  rw [core_arithmetic_eq_lem_20324, core_arithmetic_eq_lem_20324, core_arithmetic_eq_lem_20324, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem core_arithmetic_eq_lem_15926 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) :
    (matrixLinearDef_806 A B)ᵀ = matrixLinearDef_806 Aᵀ Bᵀ := by
  rw [core_arithmetic_eq_lem_20324, core_arithmetic_eq_lem_20324, transpose_reindex, fromBlocks_transpose]
  simp

theorem core_arithmetic_eq_lem_9640 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) : (matrixLinearDef_806 A B).map f = matrixLinearDef_806 (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective y
  simp only [map_apply, core_arithmetic_eq_lem_15326]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem core_arithmetic_eq_lem_25636 : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = matrixLinearDef_806 (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective y
  rw [core_arithmetic_eq_lem_15326]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [core_arithmetic_eq_lem_594, core_arithmetic_eq_lem_20332, core_arithmetic_eq_lem_5570, core_arithmetic_eq_lem_4994, Matrix.J, one_apply, (convex_measure_eq_lem_4402 g₁ r₁ g r).injective.eq_iff]

theorem core_arithmetic_mem_lem_418 (γ₁ : IsMultiplicativeSpectrumPoint (g₁ + r₁)) (γ : IsMultiplicativeSpectrumPoint (g + r)) :
    matrixLinearDef_806 γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, core_arithmetic_eq_lem_25636 (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), core_arithmetic_eq_lem_15926, core_arithmetic_eq_lem_15854,
    core_arithmetic_eq_lem_15854, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem core_arithmetic_eq_lem_16356 {g r : ℕ} (γ : AbelianHeightsNs14 (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem core_arithmetic_eq_lem_10734 (γ₁ : IsMultiplicativeSpectrumPoint (g₁ + r₁)) (γ : IsMultiplicativeSpectrumPoint (g + r)) (h₁ : MatrixLinearNs1276 γ₁) (h : MatrixLinearNs1276 γ) (j : Fin (r₁ + r)) :
    matrixLinearDef_806 γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective x
  have hc : ∀ k, (matrixLinearDef_806 γ₁.1 γ.1 *ᵥ Pi.single k 1) (coreArithmeticDef_2812 g₁ r₁ g r u) = matrixLinearDef_806 γ₁.1 γ.1 (coreArithmeticDef_2812 g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : artinGaloisDef_1040 ((g₁ + g) + (r₁ + r))) =
        coreArithmeticDef_2812 g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [core_arithmetic_eq_lem_594, core_arithmetic_eq_lem_18648]
    rw [hk, hc, core_arithmetic_eq_lem_15326]; simp only [Pi.single_apply, (coreArithmeticDef_2812 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using core_arithmetic_eq_lem_16356 γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : artinGaloisDef_1040 ((g₁ + g) + (r₁ + r))) =
        coreArithmeticDef_2812 g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [core_arithmetic_eq_lem_5570, core_arithmetic_eq_lem_12984]
    rw [hk, hc, core_arithmetic_eq_lem_15326]; simp only [Pi.single_apply, (coreArithmeticDef_2812 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using core_arithmetic_eq_lem_16356 γ.1 h j₂ y

theorem core_arithmetic_eq_lem_1160 (M : AbelianHeightsNs14 (g₁ + r₁) ℂ) (N : AbelianHeightsNs14 (g + r) ℂ) :
    (matrixLinearDef_806 M N).toBlocks₁₁ = zmodDef_96 M.toBlocks₁₁ N.toBlocks₁₁ ∧ (matrixLinearDef_806 M N).toBlocks₁₂ = zmodDef_96 M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (matrixLinearDef_806 M N).toBlocks₂₁ = zmodDef_96 M.toBlocks₂₁ N.toBlocks₂₁ ∧ (matrixLinearDef_806 M N).toBlocks₂₂ = zmodDef_96 M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective y
    rw [core_arithmetic_eq_lem_1844]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← core_arithmetic_eq_lem_594, ← core_arithmetic_eq_lem_20332, ← core_arithmetic_eq_lem_5570, ← core_arithmetic_eq_lem_4994, core_arithmetic_eq_lem_15326] <;> simp

theorem core_arithmetic_eq_lem_7782 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) :
    zmodDef_96 s T = reindex (convex_measure_eq_lem_4402 g₁ r₁ g r) (convex_measure_eq_lem_4402 g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem core_arithmetic_eq_lem_13836 (A A' : ArtinGaloisNs1088 (g₁ + r₁)) (B B' : ArtinGaloisNs1088 (g + r)) : zmodDef_96 A B * zmodDef_96 A' B' = zmodDef_96 (A * A') (B * B') := by
  rw [core_arithmetic_eq_lem_7782, core_arithmetic_eq_lem_7782, core_arithmetic_eq_lem_7782, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem core_arithmetic_eq_lem_14372 (A A' : ArtinGaloisNs1088 (g₁ + r₁)) (B B' : ArtinGaloisNs1088 (g + r)) : zmodDef_96 A B + zmodDef_96 A' B' = zmodDef_96 (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, core_arithmetic_eq_lem_1844]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem det_ne_zero_lem_64 : zmodDef_96 (1 : ArtinGaloisNs1088 (g₁ + r₁)) (1 : ArtinGaloisNs1088 (g + r)) = 1 := by
  rw [core_arithmetic_eq_lem_7782, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem core_arithmetic_eq_of_det_lem_36 (A : ArtinGaloisNs1088 (g₁ + r₁)) (B : ArtinGaloisNs1088 (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (zmodDef_96 A B)⁻¹ = zmodDef_96 A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [core_arithmetic_eq_lem_13836, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    det_ne_zero_lem_64]

theorem core_arithmetic_eq_lem_710 (γ₁ : AbelianHeightsNs14 (g₁ + r₁) ℤ) (γ : AbelianHeightsNs14 (g + r) ℤ) (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) :
    den (matrixLinearDef_806 γ₁ γ) (zmodDef_96 s T) = zmodDef_96 (den γ₁ s) (den γ T) := by
  simp only [den, core_arithmetic_eq_lem_9640 _ Int.cast_zero, (core_arithmetic_eq_lem_1160 _ _).2.2.1, (core_arithmetic_eq_lem_1160 _ _).2.2.2, core_arithmetic_eq_lem_13836, core_arithmetic_eq_lem_14372]

theorem core_arithmetic_eq_of_det_lem_26 (γ₁ : AbelianHeightsNs14 (g₁ + r₁) ℤ) (γ : AbelianHeightsNs14 (g + r) ℤ) (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    arithmeticAction (matrixLinearDef_806 γ₁ γ) (zmodDef_96 s T) = zmodDef_96 (arithmeticAction γ₁ s) (arithmeticAction γ T) := by
  have hd := core_arithmetic_eq_lem_710 γ₁ γ s T
  unfold arithmeticAction
  rw [hd, core_arithmetic_eq_of_det_lem_36 _ _ hs hT]
  simp only [core_arithmetic_eq_lem_9640 _ Int.cast_zero, (core_arithmetic_eq_lem_1160 _ _).1, (core_arithmetic_eq_lem_1160 _ _).2.1, core_arithmetic_eq_lem_13836, core_arithmetic_eq_lem_14372]

theorem det_ne_zero_lem_142 (hL2 : MatrixLinearNs2372.ArtinGaloisNs94) (h2 : IsMatrixLinearIffPred122) (h3 : IsMatrixLinearIffPred138) {g r : ℕ} (γ : IsMultiplicativeSpectrumPoint (g + r)) (hγ : MatrixLinearNs1276 γ)
    (T : ArtinGaloisNs1088 (g + r)) (hT : T ∈ absDef_574 g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (tau_2 T) hT.2).1

theorem core_arithmetic_mem_lem_1216 (hL2 : MatrixLinearNs2372.ArtinGaloisNs94) (h2 : IsMatrixLinearIffPred122) (h3 : IsMatrixLinearIffPred138) (γ₁ : IsMultiplicativeSpectrumPoint (g₁ + r₁)) (γ : IsMultiplicativeSpectrumPoint (g + r)) (h₁ : MatrixLinearNs1276 γ₁) (h : MatrixLinearNs1276 γ) :
    ∃ δ : IsMultiplicativeSpectrumPoint ((g₁ + g) + (r₁ + r)), MatrixLinearNs1276 δ ∧ δ.1 = matrixLinearDef_806 γ₁.1 γ.1 ∧
      ∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r, arithmeticAction δ.1 (zmodDef_96 s T) = zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 T) := by
  refine ⟨⟨matrixLinearDef_806 γ₁.1 γ.1, core_arithmetic_mem_lem_418 γ₁ γ⟩, fun j => core_arithmetic_eq_lem_10734 γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact core_arithmetic_eq_of_det_lem_26 _ _ _ _ (det_ne_zero_lem_142 hL2 h2 h3 γ₁ h₁ s hs) (det_ne_zero_lem_142 hL2 h2 h3 γ h T hT)

end OptimalSubvarieties.LT.CoreArithmeticNs2556
