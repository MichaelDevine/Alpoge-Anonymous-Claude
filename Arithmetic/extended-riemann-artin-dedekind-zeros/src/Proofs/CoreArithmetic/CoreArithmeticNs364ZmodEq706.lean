module

public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem zmod_eq_lem_706 {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem core_arithmetic_eq_lem_12748 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    ArtinDedekindLSeries.IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [ArtinDedekindLSeries.IsCompactAbsLePred, coreArithmeticDef_154]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem core_arithmetic_eq_lem_2050 (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ coreArithmeticDef_154 σ₁ σ₀ := by
  simp [coreArithmeticDef_154]

def bijDef_4 (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), core_arithmetic_eq_lem_2050 k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [coreArithmeticDef_154])⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364
