module
public import Proofs.Weierstrass.WeierstrassLinearMapComplexLt

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Complex Real Filter Topology
open scoped MatrixGroups Manifold

private noncomputable def complexDef_510 (τ : ℍ) (w : ℂ) (aux_sym_2375 : ℕ × ℕ) : ℂ :=
  ((aux_sym_2375.2 + 1 : ℕ) : ℂ) *
    (cexp (2 * π * Complex.I * w) ^ (aux_sym_2375.2 + 1) +
      (cexp (2 * π * Complex.I * w))⁻¹ ^ (aux_sym_2375.2 + 1) - 2) *
    cexp (2 * π * Complex.I * τ) ^ ((aux_sym_2375.1 + 1) * (aux_sym_2375.2 + 1))

private noncomputable def complexSumDef (τ : ℍ) (w : ℂ) : ℂ :=
  -(4 * (π : ℂ) ^ 2) * (1 / 12 +
    cexp (2 * π * Complex.I * w) / (1 - cexp (2 * π * Complex.I * w)) ^ 2 +
    ∑' aux_sym_2375 : ℕ × ℕ, complexDef_510 τ w aux_sym_2375)

private lemma complex_norm_eq_lem_32 (w : ℂ) :
    ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-(2 * π * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private noncomputable def auxDef_9164 (τ : ℍ) (aux_sym_2375 : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * π * τ.im)) ^ aux_sym_2375.1 *
    (4 * ((aux_sym_2375.2 + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (aux_sym_2375.2 + 1))

private lemma aux_lem_14298 (τ : ℍ) : Summable (auxDef_9164 τ) := by
  have hτ := τ.im_pos
  have hr : Real.exp (-(2 * π * τ.im)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos pi_pos) hτ))
  have hs : ‖Real.exp (-(π * τ.im))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos pi_pos hτ))
  have hf := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hg :
      Summable (fun k : ℕ => 4 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (k + 1)) := by
    have h :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(π * τ.im)) ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one 1 hs)
    refine (h.mul_left 4).congr fun k => ?_
    push_cast
    ring
  have h := Summable.mul_of_nonneg hf hg (fun _ => pow_nonneg (Real.exp_pos _).le _)
    (fun _ => by positivity)
  exact h

private lemma norm_le_lem_219 (τ : ℍ) (w : ℂ) (h0 : 0 ≤ w.im) (h1 : w.im ≤ τ.im / 2)
    (aux_sym_2375 : ℕ × ℕ) : ‖complexDef_510 τ w aux_sym_2375‖ ≤ auxDef_9164 τ aux_sym_2375 := by
  obtain ⟨n, k⟩ := aux_sym_2375
  have hτ := τ.im_pos
  have hu : ‖cexp (2 * π * Complex.I * w)‖ ≤ 1 := by
    rw [complex_norm_eq_lem_32, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hui : ‖(cexp (2 * π * Complex.I * w))⁻¹‖ ≤ Real.exp (π * τ.im) := by
    rw [norm_inv, complex_norm_eq_lem_32, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hE : 1 ≤ Real.exp (π * τ.im) := Real.one_le_exp (mul_pos pi_pos hτ).le
  have hq : ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [complex_norm_eq_lem_32, UpperHalfPlane.coe_im]
  have hr0 : 0 ≤ Real.exp (-(2 * π * τ.im)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * τ.im)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hmid :
      ‖cexp (2 * π * Complex.I * w) ^ (k + 1) + (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ ≤
        4 * Real.exp (π * τ.im) ^ (k + 1) := by
    have h_step_48525 := pow_le_one₀ (norm_nonneg _) hu (n := k + 1)
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hui (k + 1)
    have h_step_54981 := one_le_pow₀ hE (n := k + 1)
    calc _ ≤ ‖cexp (2 * π * Complex.I * w) ^ (k + 1)‖ +
          ‖(cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1)‖ + ‖(2 : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 4 * Real.exp (π * τ.im) ^ (k + 1) := by
          rw [norm_pow, norm_pow, Complex.norm_ofNat]
          linarith
  have hs : Real.exp (-(π * τ.im)) = Real.exp (π * τ.im) * Real.exp (-(2 * π * τ.im)) := by
    rw [← Real.exp_add]
    ring_nf
  have aux_sym_5406 : Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1)) ≤
      Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n := by
    rw [show (n + 1) * (k + 1) = (k + 1) + n * (k + 1) by ring, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0 hr1 (Nat.le_mul_of_pos_right n k.succ_pos)) (pow_nonneg hr0 _)
  simp only [complexDef_510, norm_mul, norm_pow, hq, Complex.norm_natCast]
  calc ((k + 1 : ℕ) : ℝ) * ‖cexp (2 * π * Complex.I * w) ^ (k + 1) +
        (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ *
          Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1))
      ≤ ((k + 1 : ℕ) : ℝ) * (4 * Real.exp (π * τ.im) ^ (k + 1)) *
        (Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n) := by
        gcongr
    _ = auxDef_9164 τ (n, k) := by
        rw [auxDef_9164, hs, mul_pow]
        ring

private lemma continuous_lem_198 (τ : ℍ) (aux_sym_2375 : ℕ × ℕ) : Continuous fun w => complexDef_510 τ w aux_sym_2375 := by
  have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
  have hi : Continuous fun w : ℂ => (cexp (2 * π * Complex.I * w))⁻¹ :=
    hu.inv₀ fun _ => Complex.exp_ne_zero _
  exact (continuous_const.mul (((hu.pow _).add (hi.pow _)).sub continuous_const)).mul
    continuous_const

theorem weierstrass_complex_eq_lem (τ : ℍ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < τ.im)
    (hz : ∀ n : ℤ, z ≠ n) :
    Summable (fun aux_sym_2375 : ℕ × ℕ => ((aux_sym_2375.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (aux_sym_2375.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (aux_sym_2375.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((aux_sym_2375.1 + 1) * (aux_sym_2375.2 + 1))) ∧
    (aux_sym_2315 τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' aux_sym_2375 : ℕ × ℕ, ((aux_sym_2375.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (aux_sym_2375.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (aux_sym_2375.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((aux_sym_2375.1 + 1) * (aux_sym_2375.2 + 1))) := by
  rcases h0.lt_or_eq with hpos | aux_sym_6647
  · exact weierstrass_complex_eq_lem_4 τ z hpos h1
  have hτ := τ.im_pos
  refine ⟨(aux_lem_14298 τ).of_norm_bounded
    (norm_le_lem_219 τ z h0 (by rw [← aux_sym_6647]; positivity)), ?_⟩
  have h_step_45742 : z ∉ (aux_sym_2315 τ).lattice := by
    intro hm
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
    have aux_sym_6739 := congrArg Complex.im hmn
    have hn : (n : ℝ) * τ.im = 0 := by simpa [aux_sym_2315, ← aux_sym_6647] using aux_sym_6739
    have hn' : n = 0 := by exact_mod_cast (mul_eq_zero.1 hn).resolve_right hτ.ne'
    subst hn'
    exact hz m (by simpa [aux_sym_2315] using hmn.symm)
  have hu1 : cexp (2 * π * Complex.I * z) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    apply hz n
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  have aux_sym_6739 : ∀ t : ℝ, (z + (t : ℂ) * Complex.I).im = t := fun t => by simp [← aux_sym_6647]
  have hw : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have aux_sym_398 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (τ.im / 2) := Ioc_mem_nhdsGT (half_pos hτ)
  have hP : Tendsto (fun t : ℝ => (aux_sym_2315 τ).weierstrassP (z + (t : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((aux_sym_2315 τ).weierstrassP z)) :=
    ((aux_sym_2315 τ).differentiableOn_weierstrassP.continuousOn.continuousAt
      ((aux_sym_2315 τ).isClosed_lattice.isOpen_compl.mem_nhds h_step_45742)).tendsto.comp hw
  have hF :
      Tendsto (fun t : ℝ => complexSumDef τ (z + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (complexSumDef τ z)) := by
    have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => cexp (2 * π * Complex.I * w) /
        (1 - cexp (2 * π * Complex.I * w)) ^ 2) z :=
      hu.continuousAt.div ((continuous_const.sub hu).pow 2).continuousAt
        (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hu1)))
    have h3 : Tendsto (fun t : ℝ => ∑' aux_sym_2375, complexDef_510 τ (z + (t : ℂ) * Complex.I) aux_sym_2375) (𝓝[>] 0)
        (𝓝 (∑' aux_sym_2375, complexDef_510 τ z aux_sym_2375)) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (t : ℝ) (aux_sym_2375 : ℕ × ℕ) => complexDef_510 τ (z + (t : ℂ) * Complex.I) aux_sym_2375)
        (aux_lem_14298 τ)
        (fun aux_sym_2375 => ((continuous_lem_198 τ aux_sym_2375).tendsto z).comp hw) ?_
      filter_upwards [aux_sym_398] with t ht aux_sym_2375
      exact norm_le_lem_219 τ (z + (t : ℂ) * Complex.I) (by rw [aux_sym_6739]; exact ht.1.le)
        (by rw [aux_sym_6739]; exact ht.2) aux_sym_2375
    exact ((tendsto_const_nhds.add (h2.tendsto.comp hw)).add h3).const_mul _
  refine tendsto_nhds_unique hP (hF.congr' ?_)
  filter_upwards [aux_sym_398] with t ht
  exact ((weierstrass_complex_eq_lem_4 τ _ (by rw [aux_sym_6739]; exact ht.1)
    (by rw [aux_sym_6739]; linarith [ht.2])).2).symm

end AuxNs3019
