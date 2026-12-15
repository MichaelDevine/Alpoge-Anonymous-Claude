import Proofs.MatrixLinear.PositivityCoeffNatDeg
import Proofs.CoreArithmetic.PositivityFinrankNatDeg
import Proofs.CombinatoricsGraph.PositivityLogAbsLe

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

def coreArithmeticDef_622 (s D₀ E : ℕ) : ℕ :=
  (2 * linearRecurrenceDef_132 s D₀) ^ s * ((linearRecurrenceDef_234 s D₀ + 1) * E)

def coreArithmeticDef_1134 (s m D₀ E h : ℕ) : ℕ :=
  IsCoeffNatDegLePred10 (coreArithmeticDef_622 s D₀ E) (linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s)
    (linearRecurrenceDef_234 s D₀) (polyMatrixDef s m D₀ (IsCoeffNatDegLePred E h (coreArithmeticDef_622 s D₀ E))))

def IsFinrankCoeffNatDegNePred (d s m D₀ E h : ℕ) : ℕ :=
  (coreArithmeticDef_622 s D₀ E + 1) * 3 ^ (2 * d * coreArithmeticDef_1134 s m D₀ E h)

theorem core_arithmetic_ne_zero_of_finrank_coeff_lem {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (IsPolyCoeffNatDegLePred6 : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, wittSubspaceDef_416 ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (IsFinrankCoeffNatDegNePred (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (linearRecurrenceDef_60 D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (linearRecurrenceDef_60 D₀ c e).natDegree ≤ coreArithmeticDef_622 s D₀ E :=
    nat_deg_le_lem_242 D₀ E c e IsPolyCoeffNatDegLePred6
  have zmodDef_48 : ∀ j ≤ coreArithmeticDef_622 s D₀ E, wittSubspaceDef_416 ((linearRecurrenceDef_60 D₀ c e).eval (j : K)) ≤
      (linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s) (linearRecurrenceDef_234 s D₀)
        (polyMatrixDef s m D₀ (IsCoeffNatDegLePred E h (coreArithmeticDef_622 s D₀ E))) : ℕ) := fun j hj =>
    core_arithmetic_le_of_abs_lem_38 D₀ _ c e he (j : K) fun i =>
      combinatorics_graph_le_of_coeff_nat_deg_lem (IsPolyCoeffNatDegLePred6 i) (hh i) hj
  have hcoeff : ∀ t, wittSubspaceDef_416 ((linearRecurrenceDef_60 D₀ c e).coeff t) ≤
      (coreArithmeticDef_1134 s m D₀ E h : ℕ) := fun t => coeff_le_of_nat_deg_lem_8 hn zmodDef_48 t
  refine core_arithmetic_ne_zero_of_finrank_coeff_lem_2 σ (linear_recurrence_ne_zero_lem_32 D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold IsFinrankCoeffNatDegNePred
  push_cast
  gcongr

end Arithmetic2.Roth.Positivity
