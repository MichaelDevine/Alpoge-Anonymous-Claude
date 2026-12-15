import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem core_arithmetic_exists_lem_1334 (β : WittSubspaceNs122 dep) : ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show IsConvexMeasureEqZeroPred14 K dep τ β (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = _
  rw [hc, IsConvexMeasureEqZeroPred14, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem sum_mem_lem_1620 (u : ℤ) (β : WittSubspaceNs122 dep) (w : MatrixLinearNs1568 K dep → ℤ) :
    absSumDef_8 K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)),
      u ^ (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) - (k + 1)) * w (IsConvexMeasureEqZeroPred14 K dep τ β (k + 1))) + u ^ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

section ArtinGaloisNs1214
variable [DecidableEq ι]

private theorem core_arithmetic_eq_lem_652 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ) (x : CoreArithmeticStruct12 K dep)
    (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_8850 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ)
    (β : WittSubspaceNs122 dep) (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) c * v (.inr (β, true), ∅) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_17502 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ)
    (β : WittSubspaceNs122 dep) (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_18530 (hR : CombinatoricsGraphNs294 K dep τ) (z : ι → K.C → ℤ)
    (v : MatrixLinearNs1568 K dep × K.C → ℤ) :
    coreArithmeticDef_1942 K dep τ z v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep z (v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, coreArithmeticDef_1942, coreArithmeticDef_356, coreArithmeticDef_2272, hR.inj_eq_lem_582.eq_iff]
  rfl

private theorem core_arithmetic_eq_lem_836 (u : ℤ) (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    coreArithmeticDef_2408 (absSumDef_8 K dep τ u) (coreArithmeticDef_2810 K dep y v) ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep (fun l I => y l I * u ^ top K τ l) (coreArithmeticDef_2408 (absSumDef_8 K dep τ u) v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : WittSubspaceNs122 dep, ((β', false) : MatrixLinearNs1586 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, coreArithmeticDef_2408, coreArithmeticDef_356, coreArithmeticDef_2272, hsum, core_arithmetic_exists_lem_1334, sum_mem_lem_1620,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, IsConvexMeasureEqZeroPred14, core_arithmetic_eq_lem_652, core_arithmetic_eq_lem_8850, ArtinGaloisStruct12, absSumDef_8]
      ring
    · simp [hc, core_arithmetic_eq_lem_652, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, coreArithmeticDef_2408, coreArithmeticDef_356, coreArithmeticDef_2272, ArtinGaloisStruct12, absSumDef_8, core_arithmetic_eq_lem_17502]
    simp

end ArtinGaloisNs1214

theorem core_arithmetic_eq_lem_16856 : IsCoreArithmeticEqPred2952 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : CombinatoricsGraphNs294 K dep τ := hR K dep τ hN hS
  exact ⟨core_arithmetic_eq_lem_18530 h, fun y v x c => core_arithmetic_eq_lem_652 y v x c, core_arithmetic_eq_lem_836, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)), u ^ (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) - (k + 1))), fun v => core_arithmetic_exists_lem_1334 (K := K) (τ := τ) β ▸ sum_mem_lem_1620 u β v⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
