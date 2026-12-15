module
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564DiffEq
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs3564
open MvPowerSeries _root_.Corollaries.CoreArithmeticNs3564.ComplexAnalyticNs8

namespace CoreArithmeticNs3690

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem coeff_eq_lem_910 (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (IsSchemesCurvesEqPred302 0)^[μ 0] ((IsSchemesCurvesEqPred302 1)^[μ 1] f) x := rfl

theorem coeff_eq_lem_424 (x : Fin 2 → ℂ) : constantCoeff (mvpoly_poly_ideal_eq_zero_lem_10 x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_910]

theorem convex_measure_eq_lem_414 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x (f + g) = mvpoly_poly_ideal_eq_zero_lem_10 x f + mvpoly_poly_ideal_eq_zero_lem_10 x g := by
  ext μ
  rw [map_add, coeff_eq_lem_910, coeff_eq_lem_910, coeff_eq_lem_910, polynomial_rings_eq_lem_54 hf hg, polynomial_rings_eq_lem_54 (abs_mem_lem_284 hf 1 _) (abs_mem_lem_284 hg 1 _)]
  simp [mul_add]

theorem matrix_linear_eq_lem_7268 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (c : ℂ) (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x (c • f) = c • mvpoly_poly_ideal_eq_zero_lem_10 x f := by
  ext μ
  rw [map_smul, coeff_eq_lem_910, coeff_eq_lem_910, complex_analytic_eq_lem_286 hf, complex_analytic_eq_lem_286 (abs_mem_lem_284 hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem deriv_eq_lem_806 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x : Fin 2 → ℂ) (i : Fin 2) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (IsSchemesCurvesEqPred302 i f) = pderiv i (mvpoly_poly_ideal_eq_zero_lem_10 x f) := by
  ext μ
  rw [coeff_pderiv, coeff_eq_lem_910, coeff_eq_lem_910]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, complex_analytic_eq_lem_600 hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (IsSchemesCurvesEqPred302 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem core_arithmetic_prop_lem_3610 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem deriv_coeff_eq_lem_40 (F : CoreArithmeticHomNs2 ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem core_arithmetic_eq_zero_lem_862 (i : Fin 2) : IsSchemesCurvesEqPred302 i 0 = 0 := complex_analytic_eq_zero_lem_48 0 i

theorem complex_analytic_prop_of_mvpoly_poly_lem_28 (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x 0 = 0 := by
  ext μ
  rw [coeff_eq_lem_910, Function.iterate_fixed (core_arithmetic_eq_zero_lem_862 1), Function.iterate_fixed (core_arithmetic_eq_zero_lem_862 0)]
  simp

theorem convex_measure_le_lem_962 (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← deriv_eq_lem_806 (one_mem poly_nat_deg_le_of_diff_norm_lem), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, complex_analytic_eq_zero_lem_48,
      complex_analytic_prop_of_mvpoly_poly_lem_28, pderiv_one]
  · rw [coeff_eq_lem_424, map_one]
    rfl

theorem matrix_le_lem_232 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x (f * g) = mvpoly_poly_ideal_eq_zero_lem_10 x f * mvpoly_poly_ideal_eq_zero_lem_10 x g := by
  suffices h : ∀ μ f g, f ∈ poly_nat_deg_le_of_diff_norm_lem → g ∈ poly_nat_deg_le_of_diff_norm_lem → coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 x (f * g)) = coeff μ (mvpoly_poly_ideal_eq_zero_lem_10 x f * mvpoly_poly_ideal_eq_zero_lem_10 x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine core_arithmetic_prop_lem_3610 (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, coeff_eq_lem_424,
      coeff_eq_lem_424, coeff_eq_lem_424]
    rfl
  · rw [deriv_coeff_eq_lem_40, deriv_coeff_eq_lem_40, ← deriv_eq_lem_806 (mul_mem hf hg), complex_analytic_eq_lem_312 hf hg,
      convex_measure_eq_lem_414 (mul_mem (complex_analytic_mem_lem_146 hf i) hg) (mul_mem hf (complex_analytic_mem_lem_146 hg i)), map_add,
      ih _ _ (complex_analytic_mem_lem_146 hf i) hg, ih _ _ hf (complex_analytic_mem_lem_146 hg i), Derivation.leibniz, ← deriv_eq_lem_806 hf,
      ← deriv_eq_lem_806 hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (mvpoly_poly_ideal_eq_zero_lem_10 x f * _)), mul_comm (mvpoly_poly_ideal_eq_zero_lem_10 x g)]

def bijDef_24 (x : Fin 2 → ℂ) : poly_nat_deg_le_of_diff_norm_lem →ₐ[ℂ] CoreArithmeticHomNs2 ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => mvpoly_poly_ideal_eq_zero_lem_10 x f
      map_add' := fun f g => convex_measure_eq_lem_414 f.2 g.2 x
      map_smul' := fun c f => matrix_linear_eq_lem_7268 f.2 c x }
    (convex_measure_le_lem_962 x) fun f g => matrix_le_lem_232 f.2 g.2 x

theorem deriv_mem_lem_28 (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x (fun z => f (z + y)) = mvpoly_poly_ideal_eq_zero_lem_10 (x + y) f := by
  ext μ
  rw [coeff_eq_lem_910, coeff_eq_lem_910, complex_analytic_eq_lem_14, complex_analytic_eq_lem_14]

theorem deriv_eq_of_diff_lem_58 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((diff_eq_lem hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem deriv_eq_lem_204 (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • IsSchemesCurvesEqPred302 0 f + v 1 • IsSchemesCurvesEqPred302 1 f := funext fun z => by
  have core_arithmetic_eq_lem_15176 : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [core_arithmetic_eq_lem_15176]
  simp [IsSchemesCurvesEqPred302]

theorem deriv_eq_lem_638 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x v : Fin 2 → ℂ) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (fun z => fderiv ℂ f z v) = mvpolyPolyDerivDef_50 v (mvpoly_poly_ideal_eq_zero_lem_10 x f) := by
  rw [deriv_eq_lem_204, convex_measure_eq_lem_414 (poly_nat_deg_le_of_diff_norm_lem.smul_mem (complex_analytic_mem_lem_146 hf 0) _) (poly_nat_deg_le_of_diff_norm_lem.smul_mem (complex_analytic_mem_lem_146 hf 1) _),
    matrix_linear_eq_lem_7268 (complex_analytic_mem_lem_146 hf 0), matrix_linear_eq_lem_7268 (complex_analytic_mem_lem_146 hf 1), deriv_eq_lem_806 hf, deriv_eq_lem_806 hf, mvpolyPolyDerivDef_50,
    Fin.sum_univ_two]

theorem deriv_mem_lem_18 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ poly_nat_deg_le_of_diff_norm_lem := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (analytic_cont_deriv_mem_lem_2 hf v)

theorem deriv_eq_lem_830 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x v : Fin 2 → ℂ) (k : ℕ) :
    (mvpolyPolyDerivDef_50 v)^[k] (mvpoly_poly_ideal_eq_zero_lem_10 x f) = mvpoly_poly_ideal_eq_zero_lem_10 x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← deriv_eq_lem_638 hf, ih (analytic_cont_deriv_mem_lem_2 hf v),
      Function.iterate_succ_apply]

theorem core_arithmetic_eq_lem_17668 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', deriv_eq_of_diff_lem_58 hf, ih (analytic_cont_deriv_mem_lem_2 hf v), Function.iterate_succ_apply]

theorem core_arithmetic_eq_lem_16768 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((mvpolyPolyDerivDef_50 v)^[k] (mvpoly_poly_ideal_eq_zero_lem_10 x f)) := by
  rw [core_arithmetic_eq_lem_17668 hf, deriv_eq_lem_830 hf, coeff_eq_lem_424]
  simp only [zero_smul, add_zero]

theorem core_arithmetic_eq_zero_lem_312 (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (x : Fin 2 → ℂ) (h : mvpoly_poly_ideal_eq_zero_lem_10 x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [core_arithmetic_eq_lem_16768 hf, h, Function.iterate_fixed (by simp [mvpolyPolyDerivDef_50]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (diff_eq_lem hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end CoreArithmeticNs3690

open CoreArithmeticNs3690 in
theorem core_arithmetic_eq_lem_13162 : CoreArithmeticNs3690 := fun x =>
  ⟨⟨bijDef_24 x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (core_arithmetic_eq_zero_lem_312 f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨complex_analytic_mem_lem_146 hf i, deriv_eq_lem_806 hf x i⟩, deriv_mem_lem_28 _ x,
      core_arithmetic_eq_lem_16768 hf x⟩⟩

end Corollaries.CoreArithmeticNs3564
