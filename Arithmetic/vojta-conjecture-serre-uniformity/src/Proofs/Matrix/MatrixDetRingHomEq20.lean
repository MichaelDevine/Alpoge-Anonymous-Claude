module
public import Proofs.PowerSeries.PowerSeriesMatrixDet2
public import Proofs.Matrix.MatrixDetRingHomEq17
public import Proofs.Matrix.MatrixDetZmod5
public import Proofs.Matrix.MatrixDetZmod

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem complex_analytic_eq_lem_5 {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have h_step_3470 : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) h_step_3470)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem eventually_lem_12 {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem lt_of_eventually_lem {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem eq_of_complex_eventually_lem_6 {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, h_step_30054, h_step_29340⟩ := (hb.and hc).exists
  obtain ⟨aux_sym_1303, aux_sym_3338⟩ := complex_analytic_eq_lem_5 (qParam_ne_zero _) h_step_30054.summable
  obtain ⟨ac, aux_sym_7769⟩ := complex_analytic_eq_lem_5 (qParam_ne_zero _) h_step_29340.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have aux_sym_398 : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (aux_sym_1303.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := aux_sym_398.iteratedDeriv_eq n
  rw [aux_sym_3338, aux_sym_7769] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem of_complex_eventually_lem_3 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (complex_analytic_eq_lem_5 (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [eq_of_complex_eventually_lem_6 hh ha (.of_forall hq)]
  exact hq τ

private theorem of_complex_lem_132 {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem lt_of_complex_eventually_lem {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := eq_of_complex_eventually_lem_6 hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using of_complex_lem_132 hτ u)
    rw [h1]
    simp
  · have h1 := eq_of_complex_eventually_lem_6 hh hb (ha.mono fun τ hτ => by
      have h2 := of_complex_lem_132 hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def AuxNs4632 (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section aux_decl_610

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem AuxNs4632.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AuxNs4632 i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem AuxNs4632.aux_decl_414 {s : ℍ → ℂ} (hs : MDiff s) : AuxNs4632 i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem AuxNs4632.congr (hF : AuxNs4632 i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : AuxNs4632 i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem AuxNs4632.aux_sym_60 (hF : AuxNs4632 i F) (hG : AuxNs4632 i G) :
    AuxNs4632 i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem AuxNs4632.mul (hF : AuxNs4632 i F) (hG : AuxNs4632 i G) :
    AuxNs4632 i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem AuxNs4632.pow (hF : AuxNs4632 i F) (n : ℕ) : AuxNs4632 i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using AuxNs4632.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem AuxNs4632.aux_decl_81 (hF : AuxNs4632 (i + 1) F) : AuxNs4632 i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem AuxNs4632.aux_lem_21151 (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, AuxNs4632 i F → AuxNs4632 i fun w => _root_.deriv (F w)) (i : ℕ) : AuxNs4632 i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem AuxNs4632.exp (hF : ∀ i, AuxNs4632 i F) (i : ℕ) :
    AuxNs4632 i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine AuxNs4632.aux_lem_21151 (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).aux_decl_81).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem AuxNs4632.aux_decl_130 (hF : ∀ i, AuxNs4632 i F) (aux_sym_8036 : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    AuxNs4632 i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 aux_sym_8036 using 2
    simp
  refine AuxNs4632.aux_lem_21151 (fun w => ((hF 0).1 w).inv (aux_sym_8036 w)) h1 (fun i hi => ?_) i
  refine (((AuxNs4632.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).aux_decl_81).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (aux_sym_8036 w)] with z hz h_step_18726
  rw [deriv_inv'' hz.differentiableAt h_step_18726, Pi.inv_apply]
  field_simp

private theorem AuxNs4632.aux_lem_492 (hF : ∀ i, AuxNs4632 i F) (aux_sym_8036 : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    AuxNs4632 i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (AuxNs4632.aux_decl_130 hF aux_sym_8036 i).pow m

private theorem AuxNs4632.sum_of_complex_lem {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    AuxNs4632 i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (complex_analytic_eq_lem_5 (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (complex_analytic_eq_lem_5 (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end aux_decl_610

private theorem complex_deriv_of_analytic_lem_2 {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private lemma zmod_lem_11 (g : SL(2, ℤ)) (ψ : matrixZmodDef_42 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma complex_exp_eq_lem_29 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    complexExpDef_6 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * complexExpDef_4 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zmodComplexLogDef_2 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  rw [complexExpDef_6, complexExpDef_4, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma AuxNs5506.aux_lem_32888 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    complexDef_141 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ *
      (complexExpDef_4 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * complexDef_332 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.complex_exp_lem_7 ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have h_step_12010 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_step_43846 : Complex.exp (24 * zmodComplexLogDef_2 0 c ψ τ₁) = Complex.exp (zmodComplexLogDef_2 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (auxDef_4245 ψ + p)) / (qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((auxDef_4245 ψ : ℤ) + p) = ((N₀ * (auxDef_4245 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [auxDef_4210, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * zmodFinsetSumDef 0 c ψ m₀ = zmodFinsetSumDef 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (auxDef_4245 ψ + p)) =
      (complexDef_332 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (zmodComplexLogDef_2 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_step_43846]
    field_simp
  have hA : qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [complexDef_141, complex_exp_eq_lem_29, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ = J
  generalize qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * complexExpDef_4 c ψ m₀ τ₁ τ₂ ^ 24 *
    complexDef_332 0 ψ τ₁ ^ N₀ * complexDef_332 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

private theorem aux_sym_7497 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem aux_lem_26031 : MDiff aux_sym_10519 :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem of_complex_deriv_lem_4 {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (aux_sym_6739 : ∀ z : ℂ, 0 < z.im → 0 < (m z).im) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex (m τ)) := by
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine UpperHalfPlane.mdifferentiable_iff.mpr
    ((hΔ.comp hm.differentiableOn aux_sym_6739).congr fun z hz => ?_)
  simp [ofComplex_apply_of_im_pos hz]

private theorem aux_lem_7444 (k : Fin 2) (ψ : matrixZmodDef_42 p) : MDiff (complexDef_332 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold complexDef_332
  split_ifs with h
  · exact of_complex_deriv_lem_4 (m := fun z => (p : ℂ) * z) (by fun_prop)
      fun z hz => by simpa using mul_pos hp hz
  all_goals
    refine of_complex_deriv_lem_4 (m := fun z => (z + _) / (p : ℂ)) (by fun_prop)
      fun z hz => ?_
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz hp

private theorem complex_analytic_eq_lem_8 : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * aux_sym_10519 τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.complex_eq_lem_59
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := complex_analytic_eq_lem_5 (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← aux_sym_7497]
    exact (ha τ).tsum_eq

private theorem complex_analytic_eq_lem_10 : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← aux_sym_7497]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem eventually_ne_lem_2 (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, aux_sym_5952, h_step_35628, h_step_53014⟩ := complex_analytic_eq_lem_8 (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * aux_sym_10519 τ₂) 0 := aux_sym_5952.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [h_step_35628]))] with τ₁ h₁ h
  exact h₁ (by rw [h_step_53014, h, sub_self])

private theorem AuxNs5506.complex_eventually_eq_lem_3 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) {A : ℕ} (hA : auxDef_5660 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, AuxNs4632 i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, h_step_52819, -, aux_sym_5417⟩ := H.zmod_complex_lt_lem
  obtain ⟨J, aux_sym_5952, h_step_35628, h_step_53014⟩ := complex_analytic_eq_lem_8 (p := p)
  obtain ⟨D, hD, hD0, h_step_12366⟩ := complex_analytic_eq_lem_10 (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have aux_sym_398 := fun τ₂ => eventually_lem_12 (aux_sym_5417 ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * complexDef_332 1 ψ w /
      ModularForm.discriminant w) ^ N₀ :=
    ((mdifferentiable_const.mul (aux_lem_7444 1 ψ)).div
      (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero).pow N₀
  have h_step_46198 : ∀ i, AuxNs4632 i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    AuxNs4632.sum_of_complex_lem (h_step_52819 ψ) fun w => (aux_sym_398 w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, AuxNs4632 i fun w z => J z - z ^ p * aux_sym_10519 w := fun i =>
    (AuxNs4632.const aux_sym_5952).aux_sym_60 ((AuxNs4632.const (analyticAt_id.pow p)).mul
      (AuxNs4632.aux_decl_414 aux_lem_26031))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((D z ^ 2) ^ N₀)⁻¹ * (D z ^ (c ψ 0 0 - 2 * N₀))⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (((hD.pow 2).pow N₀).inv (by simp [hD0]))).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((AuxNs4632.const hD').mul ((AuxNs4632.exp h_step_46198 i).pow 24)).mul
    (AuxNs4632.aux_decl_414 hs)).mul (AuxNs4632.aux_lem_492 hj (fun w => by simp [h_step_35628, hp])
      (-finsetSumDef_80 c ψ m₀) i), fun τ₂ => (aux_sym_398 τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have aux_sym_4200 : qParam p τ₁ ^ a * ((qParam p τ₁ ^ p) ^ 2) ^ N₀ = qParam p τ₁ ^ A *
      qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ finsetSumDef_80 c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, auxDef_5660, auxDef_4210]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ finsetSumDef_80 c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have h_step_31870 : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [h_step_12366, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 := zpow_ne_zero _ h_step_31870
  rw [H.aux_lem_32888 ht hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((h_step_12366 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) = k at hK ⊢
  rw [← h₁.2, h_step_53014, ← mul_sub, _root_.zpow_neg, mul_zpow, h_step_12366 τ₁,
    (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hT)))).mpr aux_sym_4200, mul_pow, mul_pow,
    mul_inv, div_eq_mul_inv _ ((aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀)]
  generalize ((aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀)⁻¹ = K
  generalize ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * complexDef_332 1 ψ τ₂ /
      ModularForm.discriminant τ₂) ^ N₀ = s
  generalize (qParam p τ₁ ^ p) ^ finsetSumDef_80 c ψ m₀ = E at hE ⊢
  field_simp

private theorem finsupp_sum_of_complex_lem {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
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

theorem AuxNs5506.zmod_complex_lt_lem_2 (H : AuxNs5506 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : matrixZmodDef_42 p, ψ.det = t → ∀ k, auxDef_5660 k c ψ m₀ N₀ ≤ A) :
    ∃ (aux_sym_8801 : matrixZmodDef_42 p → ℕ → ℍ → ℂ) (S : matrixZmodDef_42 p → MvPowerSeries (Fin 2) (aux_sym_540 p)),
      ∀ ψ : matrixZmodDef_42 p, ψ.det = t → AuxNs1798 A (complexDef_141 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, AuxNs6518 p A (aux_sym_8801 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            aux_sym_540 p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, aux_sym_8801 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - auxDef_4210 c ψ m₀ N₀
            then 0
          else aux_sym_8801 ψ ((k : ℤ) - (auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            auxDef_4210 c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
          HasSum (fun k => aux_sym_8801 ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * complexDef_141 c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.ring_hom_zmod_ne_zero_lem ht hA
  choose! Φ hΦ h_step_45708 using fun (ψ : matrixZmodDef_42 p) (hψ : ψ.det = t) =>
    H.complex_eventually_eq_lem_3 ht hψ (hA ψ hψ 0)
  obtain ⟨aux_sym_8801, hrf⟩ : ∃ aux_sym_8801 : matrixZmodDef_42 p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, aux_sym_8801 ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : matrixZmodDef_42 p, ψ.det = t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => aux_sym_8801 ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * complexDef_141 c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [complex_deriv_of_analytic_lem_2 hp0 ((hΦ ψ hψ 0).1 τ₂), h_step_45708 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have h_step_25479 : ∀ ψ : matrixZmodDef_42 p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      aux_sym_8801 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          auxDef_4210 c ψ m₀ N₀ then 0
        else aux_sym_8801 ψ ((k : ℤ) - (auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          auxDef_4210 c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine lt_of_complex_eventually_lem hp0
      (a := fun k => aux_sym_8801 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ ((zmod_lem_11 g ψ).trans hψ) (g • τ),
      eventually_lem_12 (H.zmod_lt_lem_7 ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨aux_sym_8801, fun ψ => zmodFinsetProdDef_2 c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, h_step_25479 ψ hψ,
    fun τ₂ => lt_of_eventually_lem ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have h_step_52819 : MDiff (aux_sym_8801 ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨h_step_52819, of_complex_eventually_lem_3 hp0 ((hq.pow A).mul h_step_52819) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := h_step_25479 ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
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
    refine eventually_lem_12 ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((eventually_lem_12 ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (eventually_ne_lem_2 τ₂)).mono fun τ₁ h₁ => finsupp_sum_of_complex_lem (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := eq_of_complex_eventually_lem_6 hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * aux_sym_8801 ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end AuxNs3019
