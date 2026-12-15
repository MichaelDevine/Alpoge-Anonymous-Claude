module
public import Proofs.MatrixLinear.CorollariesSumsMatrixLinearSums
public import Proofs.MatrixLinear.CorollariesDetZmodEqPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearLtPart2
public import Proofs.CoreArithmetic.CorollariesZmodZmod2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem sum_eq_lem_756 {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have h_integral_hyp_2 : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) h_integral_hyp_2)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem matrix_linear_eventually_lem_102 {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem matrix_linear_lt_lem_28 {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem matrix_linear_eq_of_has_sum_lem {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, h_step_hyp_34096, h_step_hyp_33298⟩ := (hb.and hc).exists
  obtain ⟨matrixLinearDef_184, cont_sum_eq_lem_2⟩ := sum_eq_lem_756 (qParam_ne_zero _) h_step_hyp_34096.summable
  obtain ⟨ac, supp_coeff_eq_lem_16⟩ := sum_eq_lem_756 (qParam_ne_zero _) h_step_hyp_33298.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (matrixLinearDef_184.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12.iteratedDeriv_eq n
  rw [cont_sum_eq_lem_2, supp_coeff_eq_lem_16] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem has_sum_eq_lem_14 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (sum_eq_lem_756 (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [matrix_linear_eq_of_has_sum_lem hh ha (.of_forall hq)]
  exact hq τ

private theorem has_sum_coeff_eq_lem_2 {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem matrix_linear_lt_of_has_sum_lem {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := matrix_linear_eq_of_has_sum_lem hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using has_sum_coeff_eq_lem_2 hτ u)
    rw [h1]
    simp
  · have h1 := matrix_linear_eq_of_has_sum_lem hh hb (ha.mono fun τ hτ => by
      have h2 := has_sum_coeff_eq_lem_2 hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def MatrixLinearNs1848 (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section ConvexMeasureStruct48

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem MatrixLinearNs1848.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : MatrixLinearNs1848 i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem MatrixLinearNs1848.matrixDef_14 {s : ℍ → ℂ} (hs : MDiff s) : MatrixLinearNs1848 i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem MatrixLinearNs1848.congr (hF : MatrixLinearNs1848 i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : MatrixLinearNs1848 i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem MatrixLinearNs1848.core_arithmetic_prop_lem_12 (hF : MatrixLinearNs1848 i F) (hG : MatrixLinearNs1848 i G) :
    MatrixLinearNs1848 i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem MatrixLinearNs1848.mul (hF : MatrixLinearNs1848 i F) (hG : MatrixLinearNs1848 i G) :
    MatrixLinearNs1848 i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem MatrixLinearNs1848.pow (hF : MatrixLinearNs1848 i F) (n : ℕ) : MatrixLinearNs1848 i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using MatrixLinearNs1848.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem MatrixLinearNs1848.tendsto_exists_lem (hF : MatrixLinearNs1848 (i + 1) F) : MatrixLinearNs1848 i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem MatrixLinearNs1848.core_arithmetic_prop_of_abs_lem_34 (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, MatrixLinearNs1848 i F → MatrixLinearNs1848 i fun w => _root_.deriv (F w)) (i : ℕ) : MatrixLinearNs1848 i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem MatrixLinearNs1848.exp (hF : ∀ i, MatrixLinearNs1848 i F) (i : ℕ) :
    MatrixLinearNs1848 i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine MatrixLinearNs1848.core_arithmetic_prop_of_abs_lem_34 (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).tendsto_exists_lem).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem MatrixLinearNs1848.core_arithmetic_eq_lem_90 (hF : ∀ i, MatrixLinearNs1848 i F) (coeff_ne_zero_of_val_lem : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    MatrixLinearNs1848 i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 coeff_ne_zero_of_val_lem using 2
    simp
  refine MatrixLinearNs1848.core_arithmetic_prop_of_abs_lem_34 (fun w => ((hF 0).1 w).inv (coeff_ne_zero_of_val_lem w)) h1 (fun i hi => ?_) i
  refine (((MatrixLinearNs1848.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).tendsto_exists_lem).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (coeff_ne_zero_of_val_lem w)] with z hz h_step_hyp_21172
  rw [deriv_inv'' hz.differentiableAt h_step_hyp_21172, Pi.inv_apply]
  field_simp

private theorem MatrixLinearNs1848.matrix_linear_eq_lem_194 (hF : ∀ i, MatrixLinearNs1848 i F) (coeff_ne_zero_of_val_lem : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    MatrixLinearNs1848 i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (MatrixLinearNs1848.core_arithmetic_eq_lem_90 hF coeff_ne_zero_of_val_lem i).pow m

private theorem MatrixLinearNs1848.sum_eq_lem_16 {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    MatrixLinearNs1848 i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (sum_eq_lem_756 (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (sum_eq_lem_756 (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end ConvexMeasureStruct48

private theorem has_sum_eq_lem {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

private lemma det_zmod_eq_lem_2 (g : SL(2, ℤ)) (ψ : matrixZmodDef_32 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma matrix_linear_eq_lem_10016 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) * combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-sumZmodDef_18 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  rw [combinatoricsGraphDef_172, combinatoricsGraphDef_58, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma CoreArithmeticNs3226.core_arithmetic_eq_lem_25356 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    discrDef_4 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ *
      (combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discrDef_8 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.discr_eq_of_det_lem ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have h_ne_zero_hyp_408 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_le_hyp_12202 : Complex.exp (24 * sumZmodDef_18 0 c ψ τ₁) = Complex.exp (sumZmodDef_18 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (combinatoricsGraphDef_224 ψ + p)) / (qParam p τ₁ ^ sumZmodDef 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((combinatoricsGraphDef_224 ψ : ℤ) + p) = ((N₀ * (combinatoricsGraphDef_224 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [combinatoricsGraphDef_222, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * sumZmodDef 0 c ψ m₀ = sumZmodDef 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (combinatoricsGraphDef_224 ψ + p)) =
      (discrDef_8 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (sumZmodDef_18 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_le_hyp_12202]
    field_simp
  have hA : qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [discrDef_4, matrix_linear_eq_lem_10016, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ = J
  generalize qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ ^ 24 *
    discrDef_8 0 ψ τ₁ ^ N₀ * discrDef_8 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

private theorem matrix_linear_ne_zero_lem_580 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem discr_exists_lem_8 : MDiff discrMatrixDef :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem discr_eq_of_diff_lem {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (core_arithmetic_eq_of_has_deriv_lem : ∀ z : ℂ, 0 < z.im → 0 < (m z).im) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex (m τ)) := by
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine UpperHalfPlane.mdifferentiable_iff.mpr
    ((hΔ.comp hm.differentiableOn core_arithmetic_eq_of_has_deriv_lem).congr fun z hz => ?_)
  simp [ofComplex_apply_of_im_pos hz]

private theorem matrix_linear_lt_lem_108 (k : Fin 2) (ψ : matrixZmodDef_32 p) : MDiff (discrDef_8 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold discrDef_8
  split_ifs with h
  · exact discr_eq_of_diff_lem (m := fun z => (p : ℂ) * z) (by fun_prop)
      fun z hz => by simpa using mul_pos hp hz
  all_goals
    refine discr_eq_of_diff_lem (m := fun z => (z + _) / (p : ℂ)) (by fun_prop)
      fun z hz => ?_
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz hp

private theorem matrix_linear_eq_lem_6200 : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * discrMatrixDef τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.has_sum_prop_lem
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := sum_eq_lem_756 (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← matrix_linear_ne_zero_lem_580]
    exact (ha τ).tsum_eq

private theorem discr_eq_lem_34 : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← matrix_linear_ne_zero_lem_580]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem det_norm_eventually_lem (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, matrix_eq_zero_lem_168, h_lt_hyp_1466, h_le_hyp_14648⟩ := matrix_linear_eq_lem_6200 (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * discrMatrixDef τ₂) 0 := matrix_eq_zero_lem_168.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [h_lt_hyp_1466]))] with τ₁ h₁ h
  exact h₁ (by rw [h_le_hyp_14648, h, sub_self])

private theorem CoreArithmeticNs3226.matrix_linear_eq_of_det_lem_12 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) {A : ℕ} (hA : combinatoricsGraphDef_288 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, MatrixLinearNs1848 i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, h_step_hyp_59684, -, diff_on_diff_exists_lem_8⟩ := H.sum_lt_of_det_zmod_lem
  obtain ⟨J, matrix_eq_zero_lem_168, h_lt_hyp_1466, h_le_hyp_14648⟩ := matrix_linear_eq_lem_6200 (p := p)
  obtain ⟨D, hD, hD0, h_step_hyp_14018⟩ := discr_eq_lem_34 (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := fun τ₂ => matrix_linear_eventually_lem_102 (diff_on_diff_exists_lem_8 ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discrDef_8 1 ψ w /
      ModularForm.discriminant w) ^ N₀ :=
    ((mdifferentiable_const.mul (matrix_linear_lt_lem_108 1 ψ)).div
      (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero).pow N₀
  have h_step_hyp_52186 : ∀ i, MatrixLinearNs1848 i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    MatrixLinearNs1848.sum_eq_lem_16 (h_step_hyp_59684 ψ) fun w => (matrix_linear_eq_of_mvpoly_poly_lem_12 w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, MatrixLinearNs1848 i fun w z => J z - z ^ p * discrMatrixDef w := fun i =>
    (MatrixLinearNs1848.const matrix_eq_zero_lem_168).core_arithmetic_prop_lem_12 ((MatrixLinearNs1848.const (analyticAt_id.pow p)).mul
      (MatrixLinearNs1848.matrixDef_14 discr_exists_lem_8))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((D z ^ 2) ^ N₀)⁻¹ * (D z ^ (c ψ 0 0 - 2 * N₀))⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (((hD.pow 2).pow N₀).inv (by simp [hD0]))).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((MatrixLinearNs1848.const hD').mul ((MatrixLinearNs1848.exp h_step_hyp_52186 i).pow 24)).mul
    (MatrixLinearNs1848.matrixDef_14 hs)).mul (MatrixLinearNs1848.matrix_linear_eq_lem_194 hj (fun w => by simp [h_lt_hyp_1466, hp])
      (-sumDef_356 c ψ m₀) i), fun τ₂ => (matrix_linear_eq_of_mvpoly_poly_lem_12 τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have matrix_linear_eq_lem_5150 : qParam p τ₁ ^ a * ((qParam p τ₁ ^ p) ^ 2) ^ N₀ = qParam p τ₁ ^ A *
      qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ sumDef_356 c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, combinatoricsGraphDef_288, combinatoricsGraphDef_222]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ sumDef_356 c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have h_finrank_ne_zero_hyp_2 : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [h_step_hyp_14018, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 := zpow_ne_zero _ h_finrank_ne_zero_hyp_2
  rw [H.core_arithmetic_eq_lem_25356 ht hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((h_step_hyp_14018 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) = k at hK ⊢
  rw [← h₁.2, h_le_hyp_14648, ← mul_sub, _root_.zpow_neg, mul_zpow, h_step_hyp_14018 τ₁,
    (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hT)))).mpr matrix_linear_eq_lem_5150, mul_pow, mul_pow,
    mul_inv, div_eq_mul_inv _ ((discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀)]
  generalize ((discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀)⁻¹ = K
  generalize ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discrDef_8 1 ψ τ₂ /
      ModularForm.discriminant τ₂) ^ N₀ = s
  generalize (qParam p τ₁ ^ p) ^ sumDef_356 c ψ m₀ = E at hE ⊢
  field_simp

private theorem has_sum_sum_eq_lem {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
    (h : HasSum (fun e : Fin 2 →₀ ℕ => s e * x ^ e 0 * y ^ e 1) v) :
    (∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) ∧
      HasSum (fun k => (∑' j, s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) * x ^ k) v := by
  have h1 : HasSum (fun e : ℕ × ℕ =>
      s (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) * y ^ e.2 * x ^ e.1) v := by
    convert (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr h using 2 with e
    have he : (finTwoArrowEquiv' ℕ).symm e = Finsupp.single 0 e.1 + Finsupp.single 1 e.2 := by
      ext l
      fin_cases l <;> simp
    simp only [Function.comp_apply, he]
    simp
    ring
  have h2 : ∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j := fun k =>
    (summable_mul_right_iff (pow_ne_zero k hx)).mp (h1.summable.prod_factor k)
  exact ⟨h2, h1.prod_fiberwise fun k => (h2 k).hasSum.mul_right (x ^ k)⟩

theorem CoreArithmeticNs3226.det_coeff_eq_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ k, combinatoricsGraphDef_288 k c ψ m₀ N₀ ≤ A) :
    ∃ (norm_le_lem_972 : matrixZmodDef_32 p → ℕ → ℍ → ℂ) (S : matrixZmodDef_32 p → MvPowerSeries (Fin 2) (matrixZmodPrimeDef p)),
      ∀ ψ : matrixZmodDef_32 p, ψ.det = t → CoreArithmeticNs978 A (discrDef_4 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, PolynomialRingsNs2194 p A (norm_le_lem_972 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            matrixZmodPrimeDef p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, norm_le_lem_972 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - combinatoricsGraphDef_222 c ψ m₀ N₀
            then 0
          else norm_le_lem_972 ψ ((k : ℤ) - (combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            combinatoricsGraphDef_222 c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
          HasSum (fun k => norm_le_lem_972 ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * discrDef_4 c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.det_eq_of_zmod_lem ht hA
  choose! Φ hΦ h_mem_hyp_3536 using fun (ψ : matrixZmodDef_32 p) (hψ : ψ.det = t) =>
    H.matrix_linear_eq_of_det_lem_12 ht hψ (hA ψ hψ 0)
  obtain ⟨norm_le_lem_972, hrf⟩ : ∃ norm_le_lem_972 : matrixZmodDef_32 p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, norm_le_lem_972 ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => norm_le_lem_972 ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * discrDef_4 c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [has_sum_eq_lem hp0 ((hΦ ψ hψ 0).1 τ₂), h_mem_hyp_3536 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have h_step_hyp_28838 : ∀ ψ : matrixZmodDef_32 p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      norm_le_lem_972 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          combinatoricsGraphDef_222 c ψ m₀ N₀ then 0
        else norm_le_lem_972 ψ ((k : ℤ) - (combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          combinatoricsGraphDef_222 c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine matrix_linear_lt_of_has_sum_lem hp0
      (a := fun k => norm_le_lem_972 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ ((det_zmod_eq_lem_2 g ψ).trans hψ) (g • τ),
      matrix_linear_eventually_lem_102 (H.zmod_lt_of_det_lem_4 ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨norm_le_lem_972, fun ψ => combinatoricsGraphDef_574 c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, h_step_hyp_28838 ψ hψ,
    fun τ₂ => matrix_linear_lt_lem_28 ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have h_step_hyp_59684 : MDiff (norm_le_lem_972 ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨h_step_hyp_59684, has_sum_eq_lem_14 hp0 ((hq.pow A).mul h_step_hyp_59684) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := h_step_hyp_28838 ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
    rw [hT, one_mul, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
    have h2 : qParam p (((p : ℝ) +ᵥ τ : ℍ) : ℂ) = qParam p τ := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [coe_vadd, qParam, qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ / (p : ℝ))]
      congr 1
      push_cast
      field_simp
      ring
    have h3 : ¬(k : ℤ) < 0 := by omega
    simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, h3, ↓reduceIte, sub_zero, Int.toNat_natCast]
  · obtain ⟨Y, hY⟩ := hG ψ hψ
    refine matrix_linear_eventually_lem_102 ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((matrix_linear_eventually_lem_102 ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (det_norm_eventually_lem τ₂)).mono fun τ₁ h₁ => has_sum_sum_eq_lem (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := matrix_linear_eq_of_has_sum_lem hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * norm_le_lem_972 ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end Corollaries
