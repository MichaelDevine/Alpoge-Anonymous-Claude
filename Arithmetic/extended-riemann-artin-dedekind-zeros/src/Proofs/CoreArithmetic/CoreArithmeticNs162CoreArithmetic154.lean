module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCompactAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCoreArithmeticIff
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def coreArithmeticDef_154 (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def IsCoreArithmeticEqPred1000 (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance h_step_hyp_54164 {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (IsCoreArithmeticEqPred1000 q q' α) := by
  cases α <;> simp only [IsCoreArithmeticEqPred1000, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def zmodAbsZmodDef (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem zmod_eq_lem_86 {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem core_arithmetic_eq_lem_12748 (i : σ₁) (l : Fin N) :
    IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [IsCompactAbsLePred, coreArithmeticDef_154]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem core_arithmetic_eq_lem_16598 (i : σ₀) (l : Fin N) :
    IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (Sum.inr i, l) = q' i := by
  simp [IsCompactAbsLePred, coreArithmeticDef_154, IsCoreArithmeticEqPred1000]

private def IsZmodZmodPropPred16 (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def zmodZmodDef_44 :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') k) where
  toFun := zmodAbsZmodDef N q q'
  invFun := IsZmodZmodPropPred16 N q q'
  left_inv p := Prod.ext (funext fun k => zmod_eq_lem_86 (core_arithmetic_eq_lem_12748 N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => zmod_eq_lem_86 (core_arithmetic_eq_lem_16598 N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact zmod_eq_lem_86 (core_arithmetic_eq_lem_12748 N q q' i l) (b (Sum.inl i, l))
    · exact zmod_eq_lem_86 (core_arithmetic_eq_lem_16598 N q q' i l) (b (Sum.inr i, l))

theorem zmod_eq_lem_136 : CoreArithmeticNs118 (zmodAbsZmodDef N q q') :=
  PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (zmodZmodDef_44 N q q')

def IsZmodZmodPropPred18 {w : CombinatoricsGraphNs232} (CoreArithmeticNs3504 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)]
    (y : ConvexMeasureNs1988 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    ConvexMeasureNs1988 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (tensorLiouvilleDef_10 (zmodAbsZmodDef N q q') (zmod_eq_lem_136 N q q')
    (IsZmodZmodPropPred46 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y ρ))

variable {N}

def polynomialRingsDef_384 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def IsZmodZmodPropPred14 {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162
