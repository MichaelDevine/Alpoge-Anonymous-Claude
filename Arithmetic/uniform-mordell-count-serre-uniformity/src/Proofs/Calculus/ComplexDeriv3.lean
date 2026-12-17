module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114
open MvPowerSeries
open scoped ContDiff

namespace ComplexDerivNs

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem complex_deriv_lem_3 (hf : f ∈ aux_sym_1562) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem complex_deriv_mem_lem_5 (hf : f ∈ aux_sym_1562) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ aux_sym_1562 := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem aux_mem_lem_2441 (hf : f ∈ aux_sym_1562) (i : Fin 2) : auxDef_10045 i f ∈ aux_sym_1562 := complex_deriv_mem_lem_5 hf _

theorem aux_mem_lem_1841 (hf : f ∈ aux_sym_1562) (i : Fin 2) (n : ℕ) : (auxDef_10045 i)^[n] f ∈ aux_sym_1562 := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (aux_mem_lem_2441 hf i)

theorem aux_eq_lem_14493 (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) (i : Fin 2) :
    auxDef_10045 i (f + g) = auxDef_10045 i f + auxDef_10045 i g := funext fun z => by
  simp [auxDef_10045, fderiv_add (complex_deriv_lem_3 hf z) (complex_deriv_lem_3 hg z)]

theorem eq_of_complex_lem_685 (hf : f ∈ aux_sym_1562) (c : ℂ) (i : Fin 2) : auxDef_10045 i (c • f) = c • auxDef_10045 i f :=
  funext fun z => by simp [auxDef_10045, fderiv_const_smul (complex_deriv_lem_3 hf z)]

theorem aux_eq_lem_5040 (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) (i : Fin 2) :
    auxDef_10045 i (f * g) = auxDef_10045 i f * g + f * auxDef_10045 i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (complex_deriv_lem_3 hf z) (complex_deriv_lem_3 hg z)]
  simp [auxDef_10045]
  ring

theorem eq_zero_of_complex_lem_98 (c : ℂ) (i : Fin 2) : auxDef_10045 i (fun _ => c) = 0 := funext fun z => by
  simp [auxDef_10045]

theorem aux_eq_lem_2743 (hf : f ∈ aux_sym_1562) : auxDef_10045 0 (auxDef_10045 1 f) = auxDef_10045 1 (auxDef_10045 0 f) := by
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

theorem aux_eq_lem_9625 (hf : f ∈ aux_sym_1562) (n : ℕ) :
    (auxDef_10045 1)^[n] (auxDef_10045 0 f) = auxDef_10045 0 ((auxDef_10045 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← aux_eq_lem_2743 hf, ih (aux_mem_lem_2441 hf 1),
      Function.iterate_succ_apply]

theorem aux_eq_lem_148 (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) (i : Fin 2) (n : ℕ) :
    (auxDef_10045 i)^[n] (f + g) = (auxDef_10045 i)^[n] f + (auxDef_10045 i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, aux_eq_lem_14493 hf hg,
      ih (aux_mem_lem_2441 hf i) (aux_mem_lem_2441 hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem eq_of_complex_lem_298 (hf : f ∈ aux_sym_1562) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (auxDef_10045 i)^[n] (c • f) = c • (auxDef_10045 i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, eq_of_complex_lem_685 hf, ih (aux_mem_lem_2441 hf i),
      Function.iterate_succ_apply]

theorem eq_of_complex_lem_17 (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (auxDef_10045 i)^[n] (fun z => f (z + y)) = fun z => (auxDef_10045 i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [auxDef_10045, fderiv_comp_add_right]

end ComplexDerivNs

end AuxNs3019.AuxNs6114
