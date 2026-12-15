module
public import Proofs.CoreArithmetic.CorollariesNormEq120Part2
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
namespace Corollaries

open UpperHalfPlane

private lemma core_arithmetic_eq_lem_16732 {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (τ : ℂ) (j : ℕ) :
    Function.Periodic.qParam N ((τ + N * j) / l) =
      Complex.exp (2 * Real.pi * Complex.I * j / l) * Function.Periodic.qParam (l * N) τ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma core_arithmetic_eq_lem_25192 {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (τ : ℂ) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * j / l) * Function.Periodic.qParam (l * N) τ) ^ l =
      Function.Periodic.qParam N τ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_add, ← Complex.exp_nat_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨j, ?_⟩
  push_cast
  field_simp
  ring

private lemma core_arithmetic_eq_lem_17442 {N l : ℕ} (hl : 0 < l) (τ : ℍ) (j : ℕ) :
    ((ofComplex (((τ : ℂ) + N * j) / l) : ℍ) : ℂ) = ((τ : ℂ) + N * j) / l := by
  have core_arithmetic_eq_of_has_deriv_lem : 0 < (((τ : ℂ) + N * j) / l).im := by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    simpa [Complex.div_natCast_im] using div_pos τ.im_pos hl'
  rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]

private lemma sum_prop_of_norm_lem {l : ℕ} (hl : 0 < l) {c : ℕ → ℂ} {X : ℂ}
    (hs : Summable fun n => ‖c n * X ^ n‖) :
    ∑' n, c n * X ^ n = ∑ r : Fin l, X ^ (r : ℕ) * ∑' s, c (l * s + r) * (X ^ l) ^ s := by
  have : NeZero l := ⟨hl.ne'⟩
  set e : Fin l × ℕ ≃ ℕ := (Equiv.prodComm (Fin l) ℕ).trans (Nat.divModEquiv l).symm
    with he
  have hsum := (e.hasSum_iff.mpr hs.of_norm.hasSum)
  have h_step_hyp_26934 : ∀ r : Fin l, HasSum (fun s => (fun n => c n * X ^ n) (e (r, s)))
      (X ^ (r : ℕ) * ∑' s, c (l * s + r) * (X ^ l) ^ s) := by
    intro r
    have hinj : Function.Injective fun s : ℕ => l * s + (r : ℕ) := by
      intro a b hab
      simpa [hl.ne'] using hab
    have hsub : Summable fun s => c (l * s + r) * (X ^ l) ^ s * X ^ (r : ℕ) := by
      refine ((hs.comp_injective hinj).of_norm).congr fun s => ?_
      rw [pow_add, pow_mul]
      ring
    have h_step_hyp_7400 : Summable fun s => c (l * s + r) * (X ^ l) ^ s := by
      by_cases hX : X = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun s hs0 => ?_
        have : s ≠ 0 := by simpa using hs0
        simp [hX, hl.ne', this]
      · simpa [mul_assoc, hX] using hsub.mul_right (X ^ (r : ℕ))⁻¹
    have key : (fun s => (fun n => c n * X ^ n) (e (r, s))) =
        fun s => X ^ (r : ℕ) * (c (l * s + r) * (X ^ l) ^ s) := by
      funext s
      simp only [he, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Nat.divModEquiv_symm_apply]
      rw [show s * l + (r : ℕ) = l * s + r by ring, pow_add, pow_mul]
      ring
    rw [key]
    exact h_step_hyp_7400.hasSum.mul_left _
  exact ((hsum.prod_fiberwise h_step_hyp_26934).unique (hasSum_fintype _)).trans rfl

private lemma norm_eq_lem_78 {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ} {c : ℕ → ℂ}
    (h : PolynomialRingsNs2194 N (l * A) F c) (r : ℕ) (τ : ℍ) :
    Summable fun s => ‖c (l * s + r) * Function.Periodic.qParam N τ ^ s‖ := by
  set σ : ℍ := ofComplex (((τ : ℂ) + N * (0 : ℕ)) / l)
  set X := Function.Periodic.qParam N σ
  have hX : X = Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) / l) *
      Function.Periodic.qParam (l * N) τ := by
    simp only [X, σ, core_arithmetic_eq_lem_17442 hl τ 0]
    exact core_arithmetic_eq_lem_16732 hN hl τ 0
  have h_poly_hyp_12 : X ^ l = Function.Periodic.qParam N τ := by rw [hX]; exact core_arithmetic_eq_lem_25192 hN hl τ 0
  have h_step_hyp_61424 : X ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hinj : Function.Injective fun s : ℕ => l * s + r := by
    intro a b hab
    simpa [hl.ne'] using hab
  have hsub := (h.norm_eq_lem_120 hN σ).comp_injective hinj
  have hpos : 0 < ‖X‖ ^ r := pow_pos (norm_pos_iff.mpr h_step_hyp_61424) r
  refine (hsub.mul_right (‖X‖ ^ r)⁻¹).congr fun s => ?_
  simp only [Function.comp_apply, ← h_poly_hyp_12, norm_mul, norm_pow]
  simp only [X] at hpos ⊢
  rw [pow_add, pow_mul]
  field_simp

theorem core_arithmetic_eq_lem_24996 {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ} {c : ℕ → ℂ}
    (h : PolynomialRingsNs2194 N (l * A) F c) (r : ℕ) :
    PolynomialRingsNs2194 N A (matrixSumDef_24 N A l r c) fun s => c (l * s + r) := by
  refine ⟨?_, fun τ => ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have hq : Differentiable ℂ (Function.Periodic.qParam (N : ℝ)) :=
      Function.Periodic.differentiable_qParam
    have hT : DifferentiableOn ℂ
        (fun w => ∑' s, c (l * s + r) * Function.Periodic.qParam N w ^ s) {z | 0 < z.im} := by
      intro z hz
      have hz' : 0 < z.im := hz
      set τ₀ : ℍ := ⟨(z.im / 2 : ℝ) * Complex.I, by simpa using half_pos hz'⟩
      have hU : IsOpen {w : ℂ | z.im / 2 < w.im} :=
        isOpen_lt continuous_const Complex.continuous_im
      have hD := Complex.differentiableOn_tsum_of_summable_norm
        (F := fun s w => c (l * s + r) * Function.Periodic.qParam N w ^ s)
        (norm_eq_lem_78 hN hl h r τ₀)
        (fun s => ((hq.pow s).const_mul (c (l * s + r))).differentiableOn) hU
        (fun s w hw => by
          have hw' : z.im / 2 < w.im := hw
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          gcongr
          rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_le_exp]
          have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          have : (τ₀ : ℂ).im = z.im / 2 := by simp [τ₀]
          rw [this, div_le_div_iff_of_pos_right hN']
          nlinarith [Real.pi_pos])
      exact (hD.differentiableAt (hU.mem_nhds (half_lt_self hz'))).differentiableWithinAt
    have hinv :
        DifferentiableOn ℂ (fun w => (Function.Periodic.qParam N w ^ A)⁻¹) {z | 0 < z.im} :=
      ((hq.pow A).differentiableOn).inv fun w _ =>
        pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
    refine (hinv.mul hT).congr fun w hw => ?_
    simp only [Function.comp_apply, matrixSumDef_24, ofComplex_apply_of_im_pos hw]
    rfl
  · have polynomial_rings_eq_lem_1442 : Function.Periodic.qParam N τ ^ A ≠ 0 :=
      pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
    rw [matrixSumDef_24, mul_inv_cancel_left₀ polynomial_rings_eq_lem_1442]
    exact (norm_eq_lem_78 hN hl h r τ).of_norm.hasSum

theorem PolynomialRingsNs2194.core_arithmetic_prop_of_sum_lem_14 {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ}
    {c : ℕ → ℂ} (h : PolynomialRingsNs2194 N (l * A) F c) (τ : ℍ) (j : ℕ) :
    F (ofComplex (((τ : ℂ) + N * j) / l)) = ∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * j / l) *
        Function.Periodic.qParam (l * N) τ) ^ (r : ℕ) * matrixSumDef_24 N A l r c τ := by
  set σ : ℍ := ofComplex (((τ : ℂ) + N * j) / l)
  set X := Function.Periodic.qParam N σ
  have hX : X = Complex.exp (2 * Real.pi * Complex.I * j / l) *
      Function.Periodic.qParam (l * N) τ := by
    simp only [X, σ, core_arithmetic_eq_lem_17442 hl τ j]
    exact core_arithmetic_eq_lem_16732 hN hl τ j
  have h_poly_hyp_12 : X ^ l = Function.Periodic.qParam N τ := by rw [hX]; exact core_arithmetic_eq_lem_25192 hN hl τ j
  have polynomial_rings_eq_lem_1442 : Function.Periodic.qParam N τ ^ A ≠ 0 :=
    pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
  have hsplit := sum_prop_of_norm_lem hl (h.norm_eq_lem_120 hN σ)
  have hF : X ^ (l * A) * F σ = ∑' n, c n * X ^ n := (h.2 σ).tsum_eq.symm
  rw [hsplit, pow_mul, h_poly_hyp_12] at hF
  rw [← hX]
  calc F σ = (Function.Periodic.qParam N τ ^ A)⁻¹ *
        (Function.Periodic.qParam N τ ^ A * F σ) := by
        rw [inv_mul_cancel_left₀ polynomial_rings_eq_lem_1442]
    _ = _ := by
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [matrixSumDef_24]
        ring

end Corollaries
