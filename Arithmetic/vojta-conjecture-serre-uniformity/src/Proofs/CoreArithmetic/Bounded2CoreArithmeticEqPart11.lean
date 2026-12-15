import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_eq_lem_2236 (hR : CombinatoricsGraphNs294 K dep τ) (β : WittSubspaceNs122 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1 ∧
      ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
  unfold core_arithmetic_le_lem_14 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem sum_mem_lem_1620 (u : ℤ) (β : WittSubspaceNs122 dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_eq_hyp_2206 : core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1) (hb : ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, i))
    (w : MatrixLinearNs1568 K dep → ℤ) :
    absSumDef_8 K dep τ u w (ArtinGaloisStruct12 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (IsConvexMeasureEqZeroPred14 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, absSumDef_8, h_eq_hyp_2206, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [IsConvexMeasureEqZeroPred14, Nat.sub_zero]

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

private theorem core_arithmetic_eq_lem_836 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : MatrixLinearNs1568 K dep × K.C → ℤ) :
    artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) (coreArithmeticDef_2810 K dep y v) ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep (fun l I => y l I * u ^ core_arithmetic_le_lem_14 K τ l)
        (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
    have hsum : ∀ β' : WittSubspaceNs122 dep, ((β', false) : MatrixLinearNs1586 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, artin_galois_eq_lem_548, coreArithmeticDef_356, coreArithmeticDef_2272, hsum]
    rw [sum_mem_lem_1620 u β h_eq_hyp_2206 hb, sum_mem_lem_1620 u β h_eq_hyp_2206 hb]
    simp only [IsConvexMeasureEqZeroPred14, core_arithmetic_eq_lem_652, core_arithmetic_eq_lem_8850, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_eq_hyp_2206]
    simp only [ArtinGaloisStruct12, absSumDef_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, artin_galois_eq_lem_548, coreArithmeticDef_356, coreArithmeticDef_2272, ArtinGaloisStruct12, absSumDef_8, core_arithmetic_eq_lem_17502]
    simp

end ArtinGaloisNs1214

private theorem core_arithmetic_eq_lem_21332 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (β : WittSubspaceNs122 dep) :
    ∃ f : (CoreArithmeticStruct12 K dep → ℤ) → ℤ, ∀ v, absSumDef_8 K dep τ u v (ArtinGaloisStruct12 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [sum_mem_lem_1620 u β h_eq_hyp_2206 hb, h_eq_hyp_2206]
  rfl

theorem core_arithmetic_eq_lem_16856 : IsCoreArithmeticEqPred2952 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : CombinatoricsGraphNs294 K dep τ := hR K dep τ hN hS
  exact ⟨core_arithmetic_eq_lem_18530 h, fun y v x c => core_arithmetic_eq_lem_652 y v x c, core_arithmetic_eq_lem_836 h,
    core_arithmetic_eq_lem_21332 h⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
