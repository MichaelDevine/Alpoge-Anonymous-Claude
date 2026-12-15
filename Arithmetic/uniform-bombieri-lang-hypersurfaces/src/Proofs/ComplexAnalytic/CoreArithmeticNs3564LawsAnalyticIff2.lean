module
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564CoreArithmeticHom

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs3564
open MvPowerSeries

namespace ComplexAnalyticLawsNs

theorem analytic_iff_lem_2 {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ poly_nat_deg_le_of_diff_norm_lem ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem complex_analytic_mem_lem_66 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ poly_nat_deg_le_of_diff_norm_lem) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ poly_nat_deg_le_of_diff_norm_lem :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def analyticDerivDef (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem analytic_prop_lem_2 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (analyticDerivDef i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem analytic_prop_lem_6 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((analyticDerivDef i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact analytic_prop_lem_2 ih i

theorem complex_analytic_eq_of_analytic_lem_4 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : IsSchemesCurvesEqPred302 i (fun ε => G (a, ε)) = fun ε => analyticDerivDef i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold IsSchemesCurvesEqPred302 analyticDerivDef
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem complex_analytic_eq_of_analytic_lem_2 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (IsSchemesCurvesEqPred302 i)^[n] (fun ε => G (a, ε)) = fun ε => (analyticDerivDef i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, complex_analytic_eq_of_analytic_lem_4 (analytic_prop_lem_6 hG i n), Function.iterate_succ_apply']

def analyticCoeffDef (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 0 fun ε => U (a, ε))

theorem complex_analytic_mem_of_analytic_lem {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    analyticCoeffDef U μ ∈ poly_nat_deg_le_of_diff_norm_lem := by
  have e : analyticCoeffDef U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (analyticDerivDef 0)^[μ 0] ((analyticDerivDef 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (IsSchemesCurvesEqPred302 0)^[μ 0] ((IsSchemesCurvesEqPred302 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [complex_analytic_eq_of_analytic_lem_2 hU, complex_analytic_eq_of_analytic_lem_2 (analytic_prop_lem_6 hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (analytic_prop_lem_6 (analytic_prop_lem_6 hU 1 _) 0 _ (a, 0) trivial) hp)

def coeffDef_84 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : CoreArithmeticHomNs2 (CoreArithmeticHomNs2 ℂ) := fun μ => mvpoly_poly_ideal_eq_zero_lem_10 0 (analyticCoeffDef U μ)

theorem coeff_eq_lem_858 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (coeffDef_84 U) = mvpoly_poly_ideal_eq_zero_lem_10 0 (analyticCoeffDef U μ) := rfl

theorem coeff_eq_lem_424 (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (mvpoly_poly_ideal_eq_zero_lem_10 x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (IsSchemesCurvesEqPred302 0)^[(0 : Fin 2 →₀ ℕ) 0] ((IsSchemesCurvesEqPred302 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem coeff_mem_lem_176 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (h_le_hyp_6554 : U 0 ≠ 0) : IsUnit (coeffDef_84 U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_858, isUnit_iff_constantCoeff,
    coeff_eq_lem_424, analyticCoeffDef, coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_424]
  rw [Prod.zero_eq_mk] at h_le_hyp_6554
  exact isUnit_iff_ne_zero.2 h_le_hyp_6554

section Laws
variable (L : CoreArithmeticNs3690)
include L

theorem matrix_le_lem_232 (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ poly_nat_deg_le_of_diff_norm_lem) (hψ : ψ ∈ poly_nat_deg_le_of_diff_norm_lem) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (φ * ψ) = mvpoly_poly_ideal_eq_zero_lem_10 x φ * mvpoly_poly_ideal_eq_zero_lem_10 x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem sum_mem_lem_2118 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ poly_nat_deg_le_of_diff_norm_lem) : mvpoly_poly_ideal_eq_zero_lem_10 x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • mvpoly_poly_ideal_eq_zero_lem_10 x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : poly_nat_deg_le_of_diff_norm_lem) : poly_nat_deg_le_of_diff_norm_lem) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem sum_mem_lem_1458 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ poly_nat_deg_le_of_diff_norm_lem) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (∑ i ∈ s, φ i) = ∑ i ∈ s, mvpoly_poly_ideal_eq_zero_lem_10 x (φ i) := by
  simpa using sum_mem_lem_2118 L x s (fun _ => 1) hφ

theorem deriv_mem_lem_24 (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ poly_nat_deg_le_of_diff_norm_lem) :
    (IsSchemesCurvesEqPred302 i)^[n] φ ∈ poly_nat_deg_le_of_diff_norm_lem ∧ mvpoly_poly_ideal_eq_zero_lem_10 x ((IsSchemesCurvesEqPred302 i)^[n] φ) = (pderiv i)^[n] (mvpoly_poly_ideal_eq_zero_lem_10 x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem coeff_mem_lem_234 (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) ∈ poly_nat_deg_le_of_diff_norm_lem ∧
      mvpoly_poly_ideal_eq_zero_lem_10 0 (fun a => coeff ν (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) = coeff ν (shift (mvpoly_poly_ideal_eq_zero_lem_10 x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := deriv_mem_lem_24 L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := deriv_mem_lem_24 L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (IsSchemesCurvesEqPred302 0)^[ν 0] ((IsSchemesCurvesEqPred302 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (IsSchemesCurvesEqPred302 0)^[ν 0] ((IsSchemesCurvesEqPred302 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (IsSchemesCurvesEqPred302 0)^[ν 0] ((IsSchemesCurvesEqPred302 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := complex_analytic_mem_lem_66 m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := sum_mem_lem_2118 L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem complex_analytic_eq_lem_58 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ poly_nat_deg_le_of_diff_norm_lem) (y : Fin 2 → ℂ) :
    mvpoly_poly_ideal_eq_zero_lem_10 0 (fun z => φ (z + y)) = mvpoly_poly_ideal_eq_zero_lem_10 y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem sum_eq_of_analytic_lem {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ poly_nat_deg_le_of_diff_norm_lem) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f * mvpoly_poly_ideal_eq_zero_lem_10 0 (fun ε => U (a, ε)) = ∑ i, g i a • mvpoly_poly_ideal_eq_zero_lem_10 x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ poly_nat_deg_le_of_diff_norm_lem := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (mvpoly_poly_ideal_eq_zero_lem_10 0) (funext (hfg a))
  rw [e₁, e₂, matrix_le_lem_232 L 0 (complex_analytic_mem_lem_66 hf _) m, sum_mem_lem_2118 L 0 _ _ fun i => complex_analytic_mem_lem_66 (hh i) x,
    complex_analytic_eq_lem_58 L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [complex_analytic_eq_lem_58 L (hh i)]

end Laws

theorem complex_analytic_eq_lem_210 (L : CoreArithmeticNs3690) : AnalyticSumStruct := by
  intro κ _ f U g h x₀ x hf hU h_le_hyp_6554 hgh hfg
  refine ⟨coeffDef_84 U, coeff_mem_lem_176 h_le_hyp_6554, MvPowerSeries.ext fun μ => ?_⟩
  have polynomial_rings_eq_of_matrix_lem_166 := fun ν => (coeff_mem_lem_234 L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) * analyticCoeffDef U p.2) =
      ∑ i, coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (sum_eq_of_analytic_lem L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, analyticCoeffDef, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (mvpoly_poly_ideal_eq_zero_lem_10 x₀ f) * coeffDef_84 U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, mvpoly_poly_ideal_eq_zero_lem_10 0 (fun a => coeff p.1 (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) * mvpoly_poly_ideal_eq_zero_lem_10 0 (analyticCoeffDef U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(coeff_mem_lem_234 L x₀ hf p.1).2, coeff_eq_lem_858]
    _ = mvpoly_poly_ideal_eq_zero_lem_10 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) * analyticCoeffDef U p.2) := by
        rw [sum_mem_lem_1458 L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (mvpoly_poly_ideal_eq_zero_lem_10 (x₀ + a) f)) * analyticCoeffDef U p.2)
          fun p => Subalgebra.mul_mem _ (polynomial_rings_eq_of_matrix_lem_166 p.1) (complex_analytic_mem_of_analytic_lem hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (matrix_le_lem_232 L 0 (polynomial_rings_eq_of_matrix_lem_166 p.1) (complex_analytic_mem_of_analytic_lem hU p.2)).symm
    _ = ∑ i, coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 x (h i)) • mvpoly_poly_ideal_eq_zero_lem_10 0 (g i) := by rw [key, sum_mem_lem_2118 L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (mvpoly_poly_ideal_eq_zero_lem_10 0 (g i)) * map C (mvpoly_poly_ideal_eq_zero_lem_10 x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end ComplexAnalyticLawsNs

theorem complex_analytic_eq_lem_666 : ComplexAnalyticLawsNs := ComplexAnalyticLawsNs.complex_analytic_eq_lem_210

end Corollaries.CoreArithmeticNs3564
