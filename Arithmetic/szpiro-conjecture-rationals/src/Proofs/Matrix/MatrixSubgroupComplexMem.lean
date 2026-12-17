module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma subgroup_mem_lem_2 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma complex_lem_35 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := subgroup_mem_lem_2 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma aux_eq_lem_15205 {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : AuxNs4803 f a) (hg : AuxNs4803 g a) (τ : ℍ) :
    f τ = g τ :=
  (complex_lem_35 f a hf τ).unique (complex_lem_35 g a hg τ)

private lemma aux_mem_lem_546 (N : ℕ) : aux_sym_9510 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [aux_sym_9510]

private lemma aux_eq_lem_2009 {M p : ℕ} (hM : 1 ≤ M) (h_step_41104 : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : complexDef_604 f)
    (hinv : ∀ τ : ℍ, f (aux_sym_9510 (M / p) • τ) =
      denom (aux_sym_9510 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have h_step_54431 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' h_step_41104).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at h_step_41104
    omega
  have aux_sym_7333 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h_step_12873 : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos h_step_12873 (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at h_step_12873; simp at h_step_12873)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have h_step_44571 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (aux_sym_9510 c) u = c * u + 1 := by
    have h1 : (aux_sym_9510 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [aux_sym_9510]
    have h2 : (aux_sym_9510 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [aux_sym_9510]
    simp [denom, h1, h2]
  have h_step_37854 : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have h_step_50246 : ((aux_sym_9510 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [aux_sym_9510]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with h_step_46596
  have h_step_35858 : (v : ℂ) = τ - 1 / p := by
    rw [h_step_46596, coe_vadd]; push_cast; ring
  have aux_sym_10642 : (v : ℂ) ≠ 0 := v.ne_zero
  have h_step_15700 : ((c : ℂ) * u + 1) * τ = v := by
    rw [h_step_35858, h_step_44571]
    field_simp
    rw [h_step_54431]
    field_simp
    ring
  have aux_sym_5369 : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [h_step_44571]; field_simp)
  have aux_sym_4354 : f (aux_sym_9510 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [h_step_50246, ← h_step_15700]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [h_step_44571]; field_simp)
  have S : f (aux_sym_9510 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← aux_sym_4354, S, aux_sym_5369, ← h_step_15700]; ring
  exact mul_left_cancel₀ (by simp [hw0, aux_sym_7333, aux_sym_10642]) key

theorem aux_lem_6913 : auxDef_12913 := by
  intro M f a hM aux_sym_8343 aux_sym_4153 hfr
  refine ⟨hM, ⟨f, aux_sym_8343⟩, fun p hp h_step_41104 ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (aux_sym_9510 (M / p) • τ) =
      denom (aux_sym_9510 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [aux_eq_lem_15205 f g a aux_sym_8343 hga, aux_eq_lem_15205 f g a aux_sym_8343 hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (aux_mem_lem_546 _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := aux_eq_lem_2009 hM h_step_41104 f hfr hinv ((1 / p : ℝ) +ᵥ τ)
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
    have := complex_lem_35 f a aux_sym_8343 ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (subgroup_mem_lem_2 M) hsum 1
  rw [aux_sym_8343 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast aux_sym_4153
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end AuxNs3019
