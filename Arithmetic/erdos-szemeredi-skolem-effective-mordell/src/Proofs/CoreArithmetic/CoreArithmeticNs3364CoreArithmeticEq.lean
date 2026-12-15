import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem core_arithmetic_eq_lem_2236 (hR : CombinatoricsGraphNs294 K dep τ) (β : WittSubspaceNs122 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1 ∧ ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
  unfold core_arithmetic_le_lem_14 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem core_arithmetic_eq_lem_3082 (β : WittSubspaceNs122 dep) : ArtinGaloisStruct12 K dep τ (β, true) = .inr (β, true) := rfl

theorem core_arithmetic_eq_lem_652 (y : ι → ℤ) (v : MatrixLinearNs1568 K dep → ℤ) (x : CoreArithmeticStruct12 K dep) : coreArithmeticDef_2810 K dep y v (.inl x) = v (.inl x) := by
  simp [coreArithmeticDef_2810, sumDef_428]

theorem core_arithmetic_eq_lem_8850 (y : ι → ℤ) (v : MatrixLinearNs1568 K dep → ℤ) (β : WittSubspaceNs122 dep) :
    coreArithmeticDef_2810 K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, true)) := by
  simp [coreArithmeticDef_2810, sumDef_428]

theorem core_arithmetic_eq_lem_18530 (hR : CombinatoricsGraphNs294 K dep τ) (z : ι → ℤ) (v : MatrixLinearNs1568 K dep → ℤ) :
    coreArithmeticDef_1942 K dep τ z v ∘ ArtinGaloisStruct12 K dep τ = G.matrix_linear_exists_lem dep z (v ∘ ArtinGaloisStruct12 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : WittSubspaceNs122 dep, ArtinGaloisStruct12 K dep τ (b, false) = ArtinGaloisStruct12 K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.inj_eq_lem_582 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, coreArithmeticDef_1942, sumDef_428, hinj, G.matrix_linear_exists_lem, smul_eq_mul]
    simp [core_arithmetic_eq_lem_3082]
  · have coeff_ne_zero_of_val_lem : ∀ b : WittSubspaceNs122 dep, ArtinGaloisStruct12 K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := core_arithmetic_eq_lem_2236 hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, coreArithmeticDef_1942, sumDef_428, G.matrix_linear_exists_lem, core_arithmetic_eq_lem_3082]
    simp [coeff_ne_zero_of_val_lem]

theorem core_arithmetic_eq_lem_836 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (y : ι → ℤ) (v : MatrixLinearNs1568 K dep → ℤ) :
    absSumDef_8 K dep τ u (coreArithmeticDef_2810 K dep y v) ∘ ArtinGaloisStruct12 K dep τ =
      G.matrix_linear_exists_lem dep (fun l => y l * u ^ core_arithmetic_le_lem_14 K τ l) (absSumDef_8 K dep τ u v ∘ ArtinGaloisStruct12 K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
    simp only [Function.comp_apply, G.matrix_linear_exists_lem, smul_eq_mul, hb, core_arithmetic_eq_lem_3082, absSumDef_8, h_eq_hyp_2206, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', IsConvexMeasureEqZeroPred14, core_arithmetic_eq_lem_652, core_arithmetic_eq_lem_8850, Nat.sub_zero]
    ring
  · simp [core_arithmetic_eq_lem_3082, absSumDef_8, coreArithmeticDef_2810, sumDef_428, G.matrix_linear_exists_lem]

theorem core_arithmetic_eq_lem_21332 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (β : WittSubspaceNs122 dep) :
    ∃ f : (CoreArithmeticStruct12 K dep → ℤ) → ℤ, ∀ v, absSumDef_8 K dep τ u v (ArtinGaloisStruct12 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, absSumDef_8, h_eq_hyp_2206, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', IsConvexMeasureEqZeroPred14, Nat.sub_zero, Function.comp_apply]

theorem core_arithmetic_eq_lem_16856 : IsCoreArithmeticEqPred2952 := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : CombinatoricsGraphNs294 K dep τ := hR K dep τ hN hS
  exact ⟨core_arithmetic_eq_lem_18530 h, core_arithmetic_eq_lem_652, core_arithmetic_eq_lem_836 h, core_arithmetic_eq_lem_21332 h⟩

end Arithmetic2.E.CoreArithmeticNs3364
