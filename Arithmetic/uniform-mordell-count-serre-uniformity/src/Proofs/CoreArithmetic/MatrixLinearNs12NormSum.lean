module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticStruct24

@[expose] public section

noncomputable section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries UpperHalfPlane CongruenceSubgroup Filter Topology Function
open scoped MatrixGroups ModularForm Manifold

namespace CoreArithmeticNs1318

lemma norm_prop_of_has_sum_lem {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun m ↦ ‖c m‖ * r ^ m := by
  have hq : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr0] using hr
  have polynomial_rings_eq_lem_774 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  let τ : ℍ := ⟨Periodic.invQParam h r, Periodic.im_invQParam_pos_of_norm_lt_one hh hq polynomial_rings_eq_lem_774⟩
  have hτ : Periodic.qParam h τ = r := Periodic.qParam_right_inv hh.ne' polynomial_rings_eq_lem_774
  simpa [hτ, norm_mul, norm_pow, abs_of_pos hr0] using (hf τ).summable.norm

lemma core_arithmetic_le_of_has_sum_lem {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr'
  · simp
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  have h1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have h0 : (0 : ℝ) < r := by
    have : r ≠ 0 := by exact_mod_cast hr'
    exact_mod_cast pos_iff_ne_zero.mpr this
  simpa [FormalMultilinearSeries.ofScalars_norm] using norm_prop_of_has_sum_lem hh hf h0 h1

lemma core_arithmetic_prop_of_has_sum_lem_6 {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) : MDiff f := by
  set P := FormalMultilinearSeries.ofScalars ℂ c
  have hR := core_arithmetic_le_of_has_sum_lem hh hf
  have hP : HasFPowerSeriesOnBall P.sum P 0 1 :=
    (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hR)).mono zero_lt_one hR
  have hball : ∀ z : ℂ, 0 < z.im → Periodic.qParam h z ∈ Metric.eball (0 : ℂ) 1 := fun z hz ↦ by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact Periodic.norm_qParam_lt_one hh hz
  have heq : ∀ τ : ℍ, f τ = P.sum (Periodic.qParam h τ) := fun τ ↦ by
    have := hP.hasSum (hball τ τ.im_pos)
    simp only [zero_add, P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at this
    exact (hf τ).unique this
  rw [mdifferentiable_iff]
  intro z hz
  have hd : DifferentiableAt ℂ (fun w ↦ P.sum (Periodic.qParam h w)) z := by
    have h1 : DifferentiableAt ℂ P.sum (Periodic.qParam h z) :=
      hP.differentiableOn.differentiableAt (Metric.isOpen_eball.mem_nhds (hball z hz))
    have h2 : DifferentiableAt ℂ (Periodic.qParam h) z := by unfold Periodic.qParam; fun_prop
    exact h1.comp z h2
  refine hd.differentiableWithinAt.congr (fun w hw ↦ ?_) ?_
  · simp [heq, ofComplex_apply_of_im_pos hw]
  · simp [heq, ofComplex_apply_of_im_pos hz]

lemma tendsto_prop_of_has_sum_lem {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) : Tendsto f atImInfty (𝓝 (c 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion hh (by simpa [smul_eq_mul] using hf)

lemma tendsto_prime_eq_lem_8 {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {m : ℕ} (hc : ∀ i < m, c i = 0) :
    Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ m) atImInfty (𝓝 (c m)) := by
  have hs : ∀ τ : ℍ, HasSum (fun i ↦ c (i + m) * Periodic.qParam h τ ^ i) (f τ / Periodic.qParam h τ ^ m) := by
    intro τ
    have hq : Periodic.qParam h τ ≠ 0 := Periodic.qParam_ne_zero _
    have h1 := ((hasSum_nat_add_iff' m).mpr (hf τ)).div_const (Periodic.qParam h τ ^ m)
    have h2 : ∑ i ∈ Finset.range m, c i * Periodic.qParam h τ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc i (Finset.mem_range.mp hi)]
    rw [h2, sub_zero] at h1
    convert h1 using 1
    funext i
    rw [pow_add]
    field_simp
  simpa using tendsto_prop_of_has_sum_lem hh hs

lemma core_arithmetic_eq_zero_of_tendsto_has_sum_lem {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {N : ℕ} {L : ℂ}
    (hL : Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ N) atImInfty (𝓝 L)) : (∀ m < N, c m = 0) ∧ c N = L := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m ≤ N, ∀ i < m, c i = 0 := by
    intro m
    induction m with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm i hi
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih' i hi
      · have h1 := tendsto_prime_eq_lem_8 hh hf ih'
        have h2 : Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ i) atImInfty (𝓝 (L * 0 ^ (N - i))) := by
          refine (hL.mul ((qParam_tendsto_atImInfty hh).pow (N - i))).congr fun τ ↦ ?_
          have hq : Periodic.qParam h τ ≠ 0 := Periodic.qParam_ne_zero _
          have hN : Periodic.qParam h τ ^ N = Periodic.qParam h τ ^ i * Periodic.qParam h τ ^ (N - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hN]
          field_simp
        rw [zero_pow (by omega), mul_zero] at h2
        exact tendsto_nhds_unique h1 h2
  exact ⟨fun m hm ↦ polynomial_rings_le_of_mvpoly_poly_lem_152 N le_rfl m hm, tendsto_nhds_unique (tendsto_prime_eq_lem_8 hh hf (polynomial_rings_le_of_mvpoly_poly_lem_152 N le_rfl)) hL⟩

lemma cont_tendsto_prod_eq_lem : Tendsto (fun τ : ℍ ↦ ∏' n, (1 - ModularForm.eta_q n τ)) atImInfty (𝓝 1) := by
  have hc : ContinuousAt (fun q : ℂ ↦ ∏' n, (1 - q ^ (n + 1))) 0 :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto
  refine (h1.comp (qParam_tendsto_atImInfty (h := 1) one_pos)).congr fun τ ↦ ?_
  simp [ModularForm.eta_q_eq_pow, Periodic.qParam]

lemma core_arithmetic_eq_lem_19366 {p n s N : ℕ} (hp : 0 < p) (hN : n + s * p = 24 * N) (τ : ℂ) :
    Periodic.qParam (24 * p) τ ^ n * Periodic.qParam 24 τ ^ s = Periodic.qParam p τ ^ N := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h : (n : ℂ) + s * p = 24 * N := by exact_mod_cast hN
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  linear_combination τ * h

lemma abs_lt_lem_348 {p n s k : ℕ} (h : IsPrimeZmodDvdPred p n s k) : 24 ∣ n + s * p := by
  obtain ⟨hn, h_dvd_hyp_98, hs⟩ := h
  rcases hs with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩ <;> omega

lemma matrix_zmod_eq_lem_62 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : matrixZmodDef_28 ρ 1 φ x = φ x := by
  simp only [matrixZmodDef_28, map_one, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hxy
      exact hy (funext hxy).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · simp

def matrixHasSumDef {p s k : ℕ} [Fact p.Prime] {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (h_step_hyp_16958 : ∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ ↦ contDef_28 κ s τ x) ∣[(k : ℤ)] γ) τ =
        matrixZmodDef_28 ρ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (contDef_28 κ s τ) x)
    (a : (Fin 3 → ZMod p) → ℕ → ℂ)
    (ha : ∀ y (τ : ℍ), HasSum (fun m ↦ a y m * Periodic.qParam p τ ^ m) (contDef_28 κ s τ y)) (x : Fin 3 → ZMod p) :
    ModularForm (Gamma p) k where
  toFun τ := contDef_28 κ s τ x
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    funext τ
    have h1 := h_step_hyp_16958 γ τ x
    rw [Gamma_mem'.mp hγ, matrix_zmod_eq_lem_62] at h1
    rw [ModularForm.SL_slash] at h1
    exact h1
  holo' := core_arithmetic_prop_of_has_sum_lem_6 (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (ha x)
  bdd_at_cusps' := fun {c} hc ↦ by
    have hle : (Gamma p : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
      rintro _ ⟨γ, -, rfl⟩
      exact ⟨γ, rfl⟩
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hle)).mpr fun γ _ ↦ ?_
    have h_eq_hyp_9734 : (fun τ ↦ contDef_28 κ s τ x) ∣[(k : ℤ)] γ =
        fun τ ↦ matrixZmodDef_28 ρ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
          (contDef_28 κ s τ) x := funext fun τ ↦ h_step_hyp_16958 γ τ x
    change IsBoundedAtImInfty ((fun τ ↦ contDef_28 κ s τ x) ∣[(k : ℤ)] γ)
    rw [h_eq_hyp_9734]
    simp only [matrixZmodDef_28]
    exact (tendsto_finsetSum _ fun y _ ↦ (tendsto_prop_of_has_sum_lem
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (ha y)).const_mul _).isBigO_one ℝ

end CoreArithmeticNs1318

open CoreArithmeticNs1318 in
theorem core_arithmetic_eq_lem_8120 : IsCoreArithmeticEqPred660 := by
  intro hT p n s k _ κ ρ h_le_hyp_12504 hθ hκ hρ x
  obtain ⟨h_step_hyp_16958, matrix_linear_eq_lem_5150⟩ := hT p n s k κ ρ h_le_hyp_12504 hθ hκ hρ
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose a b hab polynomial_rings_eq_lem_496 using matrix_linear_eq_lem_5150
  let F := matrixHasSumDef (k := k) h_step_hyp_16958 (fun y m ↦ (a y m : ℂ)) (fun y τ ↦ (hab y τ).1) x
  have hF : ∀ τ, F τ = contDef_28 κ s τ x := fun _ ↦ rfl
  have hΓ : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [AddSubgroup.mem_zmultiples]
  have hab' : ∀ τ : ℍ, HasSum (fun m ↦ (a x m : ℂ) • Periodic.qParam p τ ^ m) (F τ) := fun τ ↦ by
    rw [hF]; simpa [smul_eq_mul] using (hab x τ).1
  have hq : ∀ τ : ℍ, HasSum (fun m ↦ (qExpansion p F).coeff m * Periodic.qParam p τ ^ m) (F τ) := fun τ ↦ by
    simpa [smul_eq_mul] using hasSum_qExpansion hp
      (SlashInvariantFormClass.periodic_comp_ofComplex F hΓ) F.holo'
      (isBoundedAtImInfty_of_hasSum_qExpansion hp hab') τ
  have hcoeff : ∀ m, (qExpansion p F).coeff m = a x m := fun m ↦ by
    have hd : ∀ τ : ℍ, HasSum (fun m ↦ ((qExpansion p F).coeff m - a x m) * Periodic.qParam p τ ^ m) 0 :=
      fun τ ↦ by simpa [sub_mul, hF] using (hq τ).sub (hab x τ).1
    have := (core_arithmetic_eq_zero_of_tendsto_has_sum_lem (N := m) (L := 0) hp hd (by simp)).2
    exact sub_eq_zero.mp this
  obtain ⟨N, hN⟩ := abs_lt_lem_348 hθ
  have h_eq_hyp_9104 : (n + s * p) / 24 = N := by omega
  have hL : Tendsto (fun τ ↦ contDef_28 κ s τ x / Periodic.qParam p τ ^ N) atImInfty (𝓝 (b x 0 : ℂ)) := by
    have h1 := (tendsto_prop_of_has_sum_lem hp fun τ ↦ (hab x τ).2).mul (cont_tendsto_prod_eq_lem.pow s)
    rw [one_pow, mul_one] at h1
    refine h1.congr fun τ ↦ ?_
    have h_le_hyp_5204 : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have polynomial_rings_eq_lem_774 : Periodic.qParam 24 τ ≠ 0 := Periodic.qParam_ne_zero _
    rw [← core_arithmetic_eq_lem_19366 (Fact.out : p.Prime).pos hN, contDef_28, ModularForm.eta, mul_pow]
    field_simp
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hlead⟩ := core_arithmetic_eq_zero_of_tendsto_has_sum_lem hp (fun τ ↦ (hab x τ).1) hL
  refine ⟨F, fun τ ↦ rfl, fun m ↦ ⟨a x m, hcoeff m⟩, fun m hm ↦ ?_, ?_⟩
  · rw [hcoeff, polynomial_rings_le_of_mvpoly_poly_lem_152 m (h_eq_hyp_9104 ▸ hm)]
  · rw [h_eq_hyp_9104, hcoeff, hlead, polynomial_rings_eq_lem_496 x]
    exact ((Int.castAddHom ℂ).map_finsum_of_injective Int.cast_injective _).trans
      (finsum_congr fun v ↦ (Int.castAddHom ℂ).map_finsum_of_injective Int.cast_injective _)

end Arithmetic2.Variants.MatrixLinearNs12
