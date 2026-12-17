module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma norm_coeff_lem {M : ℕ} (f : CuspForm (Gamma0 M) 2) (τ : ℍ) :
    Summable fun m : ℕ ↦ ‖(qExpansion 1 f).coeff m * Function.Periodic.qParam 1 τ ^ m‖ := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hr := qExpansionFormalMultilinearSeries_radius f one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f)
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq' : ((‖Function.Periodic.qParam 1 (τ : ℂ)‖₊ : NNReal) : ENNReal) < 1 := by
    exact_mod_cast hq
  have := (qExpansionFormalMultilinearSeries 1 f).summable_norm_mul_pow (lt_of_lt_of_le hq' hr)
  simpa [qExpansionFormalMultilinearSeries_apply_norm, norm_mul, norm_pow] using this

private lemma aux_sym_7263 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (h : ℕ) (x : ZMod h) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (((if (m : ZMod h) = x then a m else 0 : ℤ)) : ℂ) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (zmodComplexSumDef_8 a h x τ) := by
  have hs : Summable fun m : ℕ ↦ ‖(a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m‖ :=
    (norm_coeff_lem f τ).congr fun m ↦ by rw [hf m]
  have hsum : Summable fun m : ℕ ↦
      if (m : ZMod h) = x then (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m else 0 :=
    Summable.of_norm_bounded hs fun m ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  unfold zmodComplexSumDef_8
  convert hsum.hasSum using 1
  funext m
  split_ifs <;> simp

private lemma aux_le_lem_3928 {p j k M : ℕ} (hk : p ^ k ∣ M) (hj : ¬ p ^ (j + 1) ∣ M) :
    k ≤ j := by
  by_contra hlt
  exact hj ((pow_dvd_pow p (by omega)).trans hk)

private lemma zmod_ne_zero_lem_15 {n c : ℕ} (u : (ZMod n)ˣ)
    (hu : 2 * ((u : ZMod n) ^ 2 - 1) = c) (hc : ¬ n ∣ c) (t : (ZMod n)ˣ) :
    2 * (t : ZMod n) * ((u : ZMod n) ^ 2 - 1) ≠ 0 := by
  intro h0
  apply hc
  rw [← ZMod.natCast_eq_zero_iff, ← Units.mul_left_eq_zero (u := t), ← hu]
  linear_combination h0

private lemma of_weierstrass_zmod_lem_4 (h_step_11635 : zmodComplexDef_4) (h_step_14868 : weierstrassZmodPrimeDef_4)
    (h_step_50758 : zmodComplexCoeffDef) {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hΔ : W.Δ ≠ 0)
    (hE : weierstrassPrimeDef_23 W a) (hM : primeDef_160 a M) {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (h3 : 3 ≤ p ^ α) (u : (ZMod (p ^ α))ˣ)
    (hu : ∀ t : (ZMod (p ^ α))ˣ, 2 * (t : ZMod (p ^ α)) * ((u : ZMod (p ^ α)) ^ 2 - 1) ≠ 0) :
    ¬ (p ^ α) ^ 3 ∣ M := by
  intro hdvd
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨t, ht⟩ := h_step_14868 W a M p α hΔ hE hM hp hα hdvd
  obtain ⟨hM1, ⟨f, hf⟩, -⟩ := hM
  obtain ⟨g, hg⟩ := h_step_11635 a M (p ^ α) 1 hM1 ((pow_dvd_pow _ (by norm_num)).trans hdvd) ⟨f, hf⟩
  have hcoeff : ∀ n : ℕ, (qExpansion 1 g).coeff n =
      ((if (n : ZMod (p ^ α)) = 1 then a n else 0 : ℤ) : ℂ) := fun n ↦
    (ModularFormClass.qExpansion_coeff_unique (Γ := (Gamma1 M : Subgroup (GL (Fin 2) ℝ)))
      one_pos (by simp) (f := g) (fun τ ↦ by rw [hg]; exact aux_sym_7263 f a hf _ 1 τ) n).symm
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 := hcoeff 1
    simp [hE.2.1, qExpansion_zero] at h1
  have aux_sym_2075 : p ^ α ∣ M := (dvd_pow_self _ three_ne_zero).trans hdvd
  have h_step_34892 : 4 < M / p ^ α := by
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · simp [h0] at hc; omega
      · exact h0
    have hq : M / p ^ α = (p ^ α) ^ 2 * c := by
      rw [hc, show (p ^ α) ^ 3 * c = p ^ α * ((p ^ α) ^ 2 * c) by ring]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hq]
    nlinarith
  exact hu t (h_step_50758 M (p ^ α) g _ (t : ZMod (p ^ α)) aux_sym_2075 h_step_34892 hg0 hcoeff (by rw [hg]; exact ht) u)

theorem aux_lem_996 : auxDef_5740 := by
  intro h_step_22239 h_step_48755 h_step_36126 h_step_11635 h_step_14868 h_step_50758 W a M hΔ hE hM
  have aux_sym_2643 : ¬ 2 ^ (14 + 1) ∣ M := by
    have := of_weierstrass_zmod_lem_4 h_step_11635 h_step_14868 h_step_50758 hΔ hE hM (p := 2) (α := 5) Nat.prime_two (by norm_num)
      (by norm_num) (ZMod.unitOfCoprime 3 (by norm_num))
      (zmod_ne_zero_lem_15 (c := 16) _ (by rw [ZMod.coe_unitOfCoprime]; push_cast; ring)
        (by norm_num))
    simpa [← pow_mul] using this
  have h_step_22452 : ¬ 3 ^ (5 + 1) ∣ M := by
    have := of_weierstrass_zmod_lem_4 h_step_11635 h_step_14868 h_step_50758 hΔ hE hM (p := 3) (α := 2) Nat.prime_three (by norm_num)
      (by norm_num) (ZMod.unitOfCoprime 2 (by norm_num))
      (zmod_ne_zero_lem_15 (c := 6) _ (by rw [ZMod.coe_unitOfCoprime]; push_cast; ring)
        (by norm_num))
    simpa [← pow_mul] using this
  have h_step_1583 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ^ (2 + 1) ∣ M := by
    intro p hp aux_sym_8215
    have hcop : Nat.Coprime 2 (p ^ 1) :=
      Nat.Coprime.pow_right 1 ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
    have aux_sym_10106 : ¬ p ^ 1 ∣ 6 := by
      rw [pow_one]
      intro aux_sym_10106
      have hle := Nat.le_of_dvd (by norm_num) aux_sym_10106
      interval_cases p <;> revert hp aux_sym_10106 <;> decide
    have := of_weierstrass_zmod_lem_4 h_step_11635 h_step_14868 h_step_50758 hΔ hE hM (p := p) (α := 1) hp le_rfl (by simp; omega)
      (ZMod.unitOfCoprime 2 hcop)
      (zmod_ne_zero_lem_15 (c := 6) _ (by rw [ZMod.coe_unitOfCoprime]; push_cast; ring) aux_sym_10106)
    simpa [← pow_mul] using this
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases h_step_3224 : (p : ℤ) ∣ W.Δ
  · have hmem : p ∈ W.Δ.natAbs.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h_step_3224, Int.natAbs_ne_zero.2 hΔ⟩
    have hfac : (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∣ aux_sym_5228 W :=
      Finset.dvd_prod_of_mem _ hmem
    by_cases hc : (p : ℤ) ∣ W.c₄
    · simp only [hc, ↓reduceIte] at hfac
      rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
          have := hp.two_le
          by_contra aux_sym_8036
          push Not at aux_sym_8036
          have h_step_24319 : p = 4 := by omega
          subst h_step_24319
          norm_num at hp) with rfl | rfl | aux_sym_8215
      · have hk := aux_le_lem_3928 hpk aux_sym_2643
        refine (pow_dvd_pow 2 hk).trans ?_
        rw [show 2 ^ 14 = 2 ^ 12 * 2 ^ 2 by norm_num]
        exact mul_dvd_mul (dvd_mul_right _ _) hfac
      · have hk := aux_le_lem_3928 hpk h_step_22452
        refine (pow_dvd_pow 3 hk).trans ?_
        rw [show 3 ^ 5 = 3 ^ 3 * 3 ^ 2 by norm_num]
        exact mul_dvd_mul (dvd_mul_left _ _) hfac
      · have hk := aux_le_lem_3928 hpk (h_step_1583 p hp aux_sym_8215)
        exact (pow_dvd_pow p hk).trans (hfac.trans (dvd_mul_left _ _))
    · simp only [hc, ↓reduceIte] at hfac
      have aux_sym_6778 : aux_sym_1277 W p ≠ 0 := by
        intro h0
        have := (h_step_22239 W p hp).2 h_step_3224
        simp [h0, hc] at this
      have hsq := h_step_36126 a M p (aux_sym_1277 W p) hp hM aux_sym_6778 fun n ↦ by
        rw [hE.2.2 p n hp]
        simp [aux_sym_3242, h_step_3224]
      have hk := aux_le_lem_3928 hpk (j := 1) (by simpa using hsq)
      exact (pow_dvd_pow p hk).trans ((pow_one p).symm ▸ hfac.trans (dvd_mul_left _ _))
  · have hnd := h_step_48755 a M p (aux_sym_1277 W p) hp hM fun n ↦ by
      rw [hE.2.2 p n hp]
      simp [aux_sym_3242, h_step_3224]
    have hk := aux_le_lem_3928 hpk (j := 0) (by simpa using hnd)
    obtain rfl : k = 0 := by omega
    simp

end AuxNs3019
