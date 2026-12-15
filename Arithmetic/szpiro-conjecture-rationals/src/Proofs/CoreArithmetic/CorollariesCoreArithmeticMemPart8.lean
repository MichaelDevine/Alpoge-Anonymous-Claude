module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma core_arithmetic_mem_lem_294 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma has_sum_prop_lem_2 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : CoreArithmeticNs2810 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := core_arithmetic_mem_lem_294 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma core_arithmetic_eq_lem_23554 {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a) (hg : CoreArithmeticNs2810 g a) (τ : ℍ) :
    f τ = g τ :=
  (has_sum_prop_lem_2 f a hf τ).unique (has_sum_prop_lem_2 g a hg τ)

private lemma core_arithmetic_le_lem_1434 (N : ℕ) : matrixDetDef_74 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [matrixDetDef_74]

private lemma core_arithmetic_eq_lem_2936 {M p : ℕ} (hM : 1 ≤ M) (h_not_hyp_164 : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : IsMatrixLinearExistsPred600 f)
    (hinv : ∀ τ : ℍ, f (matrixDetDef_74 (M / p) • τ) =
      denom (matrixDetDef_74 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have h_eq_hyp_9538 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' h_not_hyp_164).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at h_not_hyp_164
    omega
  have prop_fld_1538 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h_ne_zero_hyp_434 : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos h_ne_zero_hyp_434 (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at h_ne_zero_hyp_434; simp at h_ne_zero_hyp_434)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have h_eq_hyp_7762 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (matrixDetDef_74 c) u = c * u + 1 := by
    have h1 : (matrixDetDef_74 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [matrixDetDef_74]
    have h2 : (matrixDetDef_74 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [matrixDetDef_74]
    simp [denom, h1, h2]
  have h_ne_zero_hyp_1368 : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have h_le_hyp_13888 : ((matrixDetDef_74 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [matrixDetDef_74]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with h_step_hyp_52626
  have h_eq_hyp_6234 : (v : ℂ) = τ - 1 / p := by
    rw [h_step_hyp_52626, coe_vadd]; push_cast; ring
  have abs_sum_le_lem_246 : (v : ℂ) ≠ 0 := v.ne_zero
  have h_step_hyp_17798 : ((c : ℂ) * u + 1) * τ = v := by
    rw [h_eq_hyp_6234, h_eq_hyp_7762]
    field_simp
    rw [h_eq_hyp_9538]
    field_simp
    ring
  have PolynomialRingsNs1186 : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [h_eq_hyp_7762]; field_simp)
  have MatrixLinearNs1124 : f (matrixDetDef_74 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [h_le_hyp_13888, ← h_step_hyp_17798]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [h_eq_hyp_7762]; field_simp)
  have S : f (matrixDetDef_74 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← MatrixLinearNs1124, S, PolynomialRingsNs1186, ← h_step_hyp_17798]; ring
  exact mul_left_cancel₀ (by simp [hw0, prop_fld_1538, abs_sum_le_lem_246]) key

theorem core_arithmetic_eq_lem_5334 : IsWittSubspaceNeZeroPred50 := by
  intro M f a hM matrix_eq_lem_2288 polynomial_rings_lt_lem_106 hfr
  refine ⟨hM, ⟨f, matrix_eq_lem_2288⟩, fun p hp h_not_hyp_164 ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (matrixDetDef_74 (M / p) • τ) =
      denom (matrixDetDef_74 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [core_arithmetic_eq_lem_23554 f g a matrix_eq_lem_2288 hga, core_arithmetic_eq_lem_23554 f g a matrix_eq_lem_2288 hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (core_arithmetic_le_lem_1434 _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := core_arithmetic_eq_lem_2936 hM h_not_hyp_164 f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := has_sum_prop_lem_2 f a matrix_eq_lem_2288 ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (core_arithmetic_mem_lem_294 M) hsum 1
  rw [matrix_eq_lem_2288 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast polynomial_rings_lt_lem_106
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end Corollaries
