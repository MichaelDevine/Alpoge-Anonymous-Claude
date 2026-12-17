module

public import Proofs.Convex.ConvexMeasurableMeasureLe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249

structure AuxNs4784 (F : ℝ → ℝ) : Prop where
  aux_sym_8596 : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure AuxNs6854 (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  aux_sym_1508 : ∀ x, HasDerivAt f (f' x) x
  bdd : AuxNs4784 f
  fld_1961 : AuxNs4784 f'
  aux_sym_10973 : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem AuxNs4784.aux_sym_226 (h : AuxNs4784 F) (a u : ℝ) : AuxNs4784 fun x => a * F (u * x) := by
  obtain ⟨aux_sym_8596, B, hB⟩ := h
  exact ⟨by fun_prop, |a| * B, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a))⟩

theorem AuxNs4784.aux_sym_75 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : AuxNs4784 F) {X V : Ω → ℝ}
    (hX : Integrable X ν) (hV : Measurable V) : Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨aux_sym_8596, B, hB⟩ := h
  exact hX.mul_bdd (c := B) (aux_sym_8596.comp hV).aestronglyMeasurable (ae_of_all _ fun ω => hB _)

theorem AuxNs4784.integrable_lem {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (h : AuxNs4784 F)
    {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.aux_sym_75 (integrable_const 1) hV

theorem AuxNs6854.aux_sym_189 (h : AuxNs6854 f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.aux_sym_10973 1 0)

theorem AuxNs6854.aux_sym_226 (h : AuxNs6854 f f' L) (u : ℝ) :
    AuxNs6854 (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) where
  aux_sym_1508 x := mul_comm (f' (u * x)) u ▸ (h.aux_sym_1508 (u * x)).comp x (hasDerivAt_const_mul u)
  bdd := by simpa using h.bdd.aux_sym_226 1 u
  fld_1961 := h.fld_1961.aux_sym_226 u u
  aux_sym_10973 x y := by
    rw [← mul_sub, abs_mul, ← sq_abs u]
    refine (mul_le_mul_of_nonneg_left (h.aux_sym_10973 _ _) (abs_nonneg u)).trans_eq ?_
    rw [← mul_sub, abs_mul]
    ring

theorem aux_lem_29798 : AuxNs6854 Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨by fun_prop, 1, Real.abs_sin_le_one⟩, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    fun x y => by simpa using Real.abs_cos_sub_cos_le x y⟩

theorem aux_lem_24888 : AuxNs6854 Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    ⟨by fun_prop, 1, fun x => by simpa using Real.abs_sin_le_one x⟩,
    fun x y => by simpa [neg_add_eq_sub, abs_sub_comm y x] using Real.abs_sin_sub_sin_le y x⟩

theorem AuxNs6854.aux_decl_174 (h : AuxNs6854 f f' L) (v x : ℝ) : |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have aux_sym_1508 : ∀ y ∈ uIcc v (v + x), HasDerivWithinAt (fun y => f y - y * f' v) (f' y - f' v) (uIcc v (v + x)) y :=
    fun y _ => ((h.aux_sym_1508 y).sub (hasDerivAt_mul_const (f' v))).hasDerivWithinAt
  have small : ∀ y ∈ uIcc v (v + x), ‖f' y - f' v‖ ≤ L * |x| := fun y hy =>
    (h.aux_sym_10973 y v).trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) h.aux_sym_189)
  have := (convex_uIcc v (v + x)).norm_image_sub_le_of_norm_hasDerivWithin_le aux_sym_1508 small left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  convert this using 2
  ring
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem AuxNs6854.aux_sym_5917 (h : AuxNs6854 f f' L) {X V : Ω → ℝ} (hX : AuxNs6731 ν X) (hV : Measurable V) {c : ℝ} (hc : 0 ≤ c)
    (aux_sym_2999 : ∫ ω, X ω * f (V ω) ∂ν = 0) (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤ L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have hU : Measurable fun ω => V ω + X ω := hV.add hX.aux_sym_8596
  have i₁ := h.bdd.aux_sym_75 hX.integrable_lem hU
  have i₂ := h.bdd.aux_sym_75 hX.integrable_lem hV
  have i₃ := h.fld_1961.aux_sym_75 (hX.pow 2).integrable_lem hV
  have i₄ := (h.fld_1961.integrable_lem (ν := ν) hU).const_mul c
  have i₅ := (h.fld_1961.integrable_lem (ν := ν) hV).const_mul c
  have i₆ := hX.integrable_lem.abs.const_mul c
  have split : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, (X ω * f (V ω + X ω) - X ω * f (V ω) - X ω ^ 2 * f' (V ω)) + (c * f' (V ω) - c * f' (V ω + X ω)) ∂ν := by
    rw [integral_add (((i₁.sub' i₂)).sub' i₃) (i₅.sub' i₄), integral_sub (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂, integral_sub i₅ i₄, aux_sym_2999, var, integral_const_mul, integral_const_mul]
    ring
  rw [split, ← integral_const_mul, ← integral_add (hX.int 3) i₆, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hX.int 3).add i₆).const_mul L) (ae_of_all _ fun ω => ?_)
  have taylor := mul_le_mul_of_nonneg_left (h.aux_decl_174 (V ω) (X ω)) (abs_nonneg (X ω))
  have aux_sym_10973 := mul_le_mul_of_nonneg_left (h.aux_sym_10973 (V ω) (V ω + X ω)) hc
  rw [sub_add_cancel_left, abs_neg, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, mul_sub] at aux_sym_10973
  rw [← abs_mul, ← sq_abs (X ω)] at taylor
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ taylor) aux_sym_10973).trans_eq (by ring))
  rw [Real.norm_eq_abs]
  congr 1
  ring

theorem AuxNs6854.aux_lem_504 (h : AuxNs6854 f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ} (hX : ∀ j, AuxNs6731 ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) (aux_sym_2999 : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν = c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hU : AuxNs6731 ν fun ω => ∑ i, X i ω := .aux_sym_39 _ fun j _ => hX j
  have split : ∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν = ∑ j, ∫ ω, X j ω * f (∑ i, X i ω) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => h.bdd.aux_sym_75 (hX j).integrable_lem hU.aux_sym_8596]
    simp only [Finset.sum_mul]
  rw [split, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [sub_add_cancel] using h.aux_sym_5917 (hX j) (hU.aux_sym_60 (hX j)).aux_sym_8596 (hc j) (aux_sym_2999 j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem integral_exp_of_integrable_lem {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) : ∫ x, g x * exp (s * x * I) ∂μ =
    (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  have i₁ : Integrable (fun x => ((g x * Real.cos (s * x) : ℝ) : ℂ)) μ :=
    ((aux_lem_24888.aux_sym_226 s).bdd.aux_sym_75 hg measurable_id').ofReal
  have i₂ : Integrable (fun x => ((g x * Real.sin (s * x) : ℝ) : ℂ)) μ :=
    ((aux_lem_29798.aux_sym_226 s).bdd.aux_sym_75 hg measurable_id').ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i₁ (i₂.mul_const I)]
  congr 1
  ext x
  rw [exp_mul_I]
  simp
  ring

private theorem deriv_of_integrable_integral_lem (int : Integrable id μ)
    (h_step_49906 : ∀ f f' L, AuxNs6854 f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have lp : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have aux_sym_1508 := ((contDiff_charFun lp).differentiable (by simp) s).hasDerivAt
  have val := iteratedDeriv_charFun (t := s) lp
  have char := integral_exp_of_integrable_lem (μ := μ) (integrable_const 1) s
  have aux_sym_7527 := integral_exp_of_integrable_lem int s
  have cos := h_step_49906 _ _ _ (aux_lem_24888.aux_sym_226 s)
  have sin := h_step_49906 _ _ _ (aux_lem_29798.aux_sym_226 s)
  simp only [iteratedDeriv_one, pow_one] at val
  simp only [ofReal_one, one_mul, ← charFun_apply_real] at char
  simp only [id] at aux_sym_7527
  rw [integral_const_mul, integral_neg] at cos
  rw [integral_const_mul] at sin
  rw [val, aux_sym_7527, cos, sin] at aux_sym_1508
  convert aux_sym_1508 using 1
  rw [char]
  push_cast
  linear_combination -(c * s * (∫ x, Real.cos (s * x) ∂μ : ℝ)) * I_mul_I

theorem eq_of_integrable_integral_lem_2 (int : Integrable id μ)
    (h_step_49906 : ∀ f f' L, AuxNs6854 f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) : μ = gaussianReal 0 c := by
  have factor : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (c * s ^ 2 / 2)) (exp (c * s ^ 2 / 2) * (c * s)) s := fun s => by
    have := ((((hasDerivAt_pow 2 (s : ℂ)).const_mul (c : ℂ)).div_const 2).cexp).comp_ofReal
    convert this using 1
    simp
    ring
  have flat : ∀ s : ℝ, HasDerivAt (fun s : ℝ => charFun μ s * exp (c * s ^ 2 / 2)) 0 s := fun s => by
    convert (deriv_of_integrable_integral_lem int h_step_49906 s).mul (factor s) using 1
    ring
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [charFun_zero, probReal_univ, ofReal_one, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, exp_zero, mul_one] at const
  rw [charFun_gaussianReal, eq_inv_of_mul_eq_one_left const, ← exp_neg]
  simp
end Char

end aux_sym_4249
