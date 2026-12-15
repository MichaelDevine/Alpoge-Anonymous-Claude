module
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564CoreArithmeticHom
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs3564
open MvPowerSeries
open scoped ContDiff

namespace ComplexAnalyticNs8

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem diff_eq_lem (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem analytic_cont_deriv_mem_lem_2 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ poly_nat_deg_le_of_diff_norm_lem := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem complex_analytic_mem_lem_146 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (i : Fin 2) : IsSchemesCurvesEqPred302 i f ∈ poly_nat_deg_le_of_diff_norm_lem := analytic_cont_deriv_mem_lem_2 hf _

theorem abs_mem_lem_284 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (i : Fin 2) (n : ℕ) : (IsSchemesCurvesEqPred302 i)^[n] f ∈ poly_nat_deg_le_of_diff_norm_lem := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (complex_analytic_mem_lem_146 hf i)

theorem complex_analytic_eq_lem_898 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) (i : Fin 2) :
    IsSchemesCurvesEqPred302 i (f + g) = IsSchemesCurvesEqPred302 i f + IsSchemesCurvesEqPred302 i g := funext fun z => by
  simp [IsSchemesCurvesEqPred302, fderiv_add (diff_eq_lem hf z) (diff_eq_lem hg z)]

theorem deriv_mem_lem_34 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (c : ℂ) (i : Fin 2) : IsSchemesCurvesEqPred302 i (c • f) = c • IsSchemesCurvesEqPred302 i f :=
  funext fun z => by simp [IsSchemesCurvesEqPred302, fderiv_const_smul (diff_eq_lem hf z)]

theorem complex_analytic_eq_lem_312 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) (i : Fin 2) :
    IsSchemesCurvesEqPred302 i (f * g) = IsSchemesCurvesEqPred302 i f * g + f * IsSchemesCurvesEqPred302 i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (diff_eq_lem hf z) (diff_eq_lem hg z)]
  simp [IsSchemesCurvesEqPred302]
  ring

theorem complex_analytic_eq_zero_lem_48 (c : ℂ) (i : Fin 2) : IsSchemesCurvesEqPred302 i (fun _ => c) = 0 := funext fun z => by
  simp [IsSchemesCurvesEqPred302]

theorem deriv_eq_lem_152 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) : IsSchemesCurvesEqPred302 0 (IsSchemesCurvesEqPred302 1 f) = IsSchemesCurvesEqPred302 1 (IsSchemesCurvesEqPred302 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem complex_analytic_eq_lem_600 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (n : ℕ) :
    (IsSchemesCurvesEqPred302 1)^[n] (IsSchemesCurvesEqPred302 0 f) = IsSchemesCurvesEqPred302 0 ((IsSchemesCurvesEqPred302 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← deriv_eq_lem_152 hf, ih (complex_analytic_mem_lem_146 hf 1),
      Function.iterate_succ_apply]

theorem polynomial_rings_eq_lem_54 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) (i : Fin 2) (n : ℕ) :
    (IsSchemesCurvesEqPred302 i)^[n] (f + g) = (IsSchemesCurvesEqPred302 i)^[n] f + (IsSchemesCurvesEqPred302 i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, complex_analytic_eq_lem_898 hf hg,
      ih (complex_analytic_mem_lem_146 hf i) (complex_analytic_mem_lem_146 hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem complex_analytic_eq_lem_286 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (IsSchemesCurvesEqPred302 i)^[n] (c • f) = c • (IsSchemesCurvesEqPred302 i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, deriv_mem_lem_34 hf, ih (complex_analytic_mem_lem_146 hf i),
      Function.iterate_succ_apply]

theorem complex_analytic_eq_lem_14 (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (IsSchemesCurvesEqPred302 i)^[n] (fun z => f (z + y)) = fun z => (IsSchemesCurvesEqPred302 i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [IsSchemesCurvesEqPred302, fderiv_comp_add_right]

end ComplexAnalyticNs8

end Corollaries.CoreArithmeticNs3564
