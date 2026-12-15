import Proofs.ConvexMeasure.ConvexMeasureNs670ContMeasurableMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Metric Filter Topology Set MeasureTheory

theorem polynomial_rings_prop_lem_12 {α ι : Type} [MeasurableSpace α] [Fintype ι] {μ : Measure α} {F : (ι → ℂ) → α → ℂ} {v : ι → ℂ} {r : ℝ} {b : α → ℝ}
    (hr : 0 < r) (m : ∀ x ∈ ball v r, AEStronglyMeasurable (F x) μ) (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball v r) ∧ ∀ x ∈ ball v r, ‖F x a‖ ≤ b a) :
    DifferentiableAt ℂ (fun x => ∫ a, F x a ∂μ) v := by
  classical
  have v0 := mem_ball_self (x := v) hr
  obtain ⟨F', d⟩ : ∃ F' : α → (ι → ℂ) →L[ℂ] ℂ, ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) v :=
    ⟨_, h.mono fun a ha => (ha.1.differentiableAt (ball_mem_nhds v hr)).hasFDerivAt⟩
  obtain ⟨c, c1, c2⟩ : ∃ c : ℕ → ℂ, (∀ n, ‖c n‖⁻¹ < r) ∧ Tendsto (fun n => ‖c n‖) atTop atTop := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨fun n => (n + (N + 1) : ℕ), fun n => lt_of_le_of_lt ?_ hN, ?_⟩ <;> simp only [Complex.norm_natCast]
    · rw [one_div]; push_cast; exact inv_anti₀ (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
    · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have m' : ∀ i, AEStronglyMeasurable (fun a => F' a (Pi.single i 1)) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a => c n • (F (v + (c n)⁻¹ • Pi.single i 1) a - F v a))
      (fun n => ((m _ (by simpa [norm_smul, Pi.norm_single] using c1 n)).sub (m v v0)).const_smul (c n))
      (d.mono fun a ha => (ha.lim (Pi.single i 1) c2 :))
  have l : ∀ᵐ a ∂μ, ∀ x ∈ ball v r, ‖F x a - F v a‖ ≤ 2 * b a / r * ‖x - v‖ := h.mono fun a ha x hx => (matrix_linear_eq_lem_2540 ha.1 ha.2 hx :)
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds v hr) m (hb.mono' (m v v0) (h.mono fun a ha => ha.2 v v0))
    ?_ l ((hb.const_mul 2).div_const r) d).2.differentiableAt
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (m' i).smul_const
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)).congr (Eventually.of_forall fun a => ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  nth_rw 2 [pi_eq_sum_univ' x]
  simp [mul_comm]

namespace IsMultiplicativeSpectrumPoint
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : IsMultiplicativeSpectrumPoint G X e d}
  {j : G → X → ℂ} {w : X → ℝ} [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]

theorem integrable_integral_eq_of_tendsto_lem (coreArithmeticDef_2748 : Continuous fun g : G => S.A (g • S.y)) {ω : G → ℝ} (hω : Integrable ω μ)
    (IsAbsExistsPred256 : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x)
    (core_arithmetic_iff_lem_206 : ∀ r : G, r • S.y = S.y → ∀ g, ω (r * g) = ω g) {I : Set ℝ} (hI : MeasurableSet I) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) {ψ : (Fin e → ℂ) → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 (3 * ρ))) :
    IntegrableOn (fun g => ψ (S.A (g • S.y)) * ω g) {g | S.q S.y (g • S.y) ∈ I} μ ∧
      ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ = ψ 0 * ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ω g ∂μ := by
  have polynomial_rings_le_lem_1280 : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have sub : closedBall (0 : Fin e → ℂ) (2 * ρ) ⊆ ball 0 (3 * ρ) := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hψ.continuousOn.mono sub)
  have mp : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → l • S.A (g • S.y) ∈ closedBall 0 (2 * ρ) := fun l hl g hg => by
    have := hρ _ hg (S.q0 _ _)
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_mul hl ((S.norm_le_lem_1164 (by linarith)).trans this.le) (norm_nonneg _) zero_le_two
  have ms : ∀ l : ℂ, ‖l‖ ≤ 2 → AEStronglyMeasurable (fun g => ψ (l • S.A (g • S.y)) * ω g)
      (μ.restrict {g | S.q S.y (g • S.y) ∈ I}) := fun l hl => ((hψ.continuousOn.comp (coreArithmeticDef_2748.const_smul l).continuousOn
    fun g hg => sub (mp l hl g hg)).aestronglyMeasurable polynomial_rings_le_lem_1280).mul hω.ofReal.1.restrict
  have IsMvpolyPolyCardExistsPred10 : ∀ l : ℂ, ‖l‖ ≤ 2 → ∀ g : G, S.q S.y (g • S.y) ∈ I → ‖ψ (l • S.A (g • S.y)) * ω g‖ ≤ M * ‖ω g‖ := fun l hl g hg => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _ (mp l hl g hg)) (norm_nonneg _)
  have ib := (hω.norm.const_mul M).restrict (s := {g | S.q S.y (g • S.y) ∈ I})
  refine ⟨by simpa only [one_smul, IntegrableOn] using ib.mono' (ms 1 (by simp)) (ae_restrict_of_forall_mem polynomial_rings_le_lem_1280 (IsMvpolyPolyCardExistsPred10 1 (by simp))), ?_⟩
  have D : DifferentiableOn ℂ (fun l : ℂ => ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (l • S.A (g • S.y)) * ω g ∂μ)
      (closedBall 0 1) := fun l hl => by
    have n : ∀ x ∈ ball (fun _ : Unit => l) 1, ‖x ()‖ ≤ 2 := fun x hx => by
      have : ‖x () - l‖ < 1 := (norm_le_pi_norm (x - fun _ => l) ()).trans_lt (mem_ball_iff_norm.1 hx)
      linarith [mem_closedBall_zero_iff.1 hl, norm_sub_norm_le (x ()) l]
    exact ((polynomial_rings_prop_lem_12 (F := fun x g => ψ (x () • S.A (g • S.y)) * ω g) one_pos (fun x hx => ms _ (n x hx)) ib
      (ae_restrict_of_forall_mem polynomial_rings_le_lem_1280 fun g hg => ⟨(hψ.comp (f := fun x : Unit → ℂ => x () • S.A (g • S.y)) (by fun_prop)
        fun x hx => sub (mp _ (n x hx) g hg)).mul_const _, fun x hx => IsMvpolyPolyCardExistsPred10 _ (n x hx) g hg⟩)).comp l (f := fun l _ => l)
      (by fun_prop)).differentiableWithinAt
  have := Complex.eqOn_of_eqOn_frontier isBounded_ball (D.diffContOnCl_ball subset_rfl) (diffContOnCl_const
    (c := ∫ g in {g | S.q S.y (g • S.y) ∈ I}, ψ (S.A (g • S.y)) * ω g ∂μ)) (fun l hl => by
      obtain ⟨r, r1, r2⟩ := IsAbsExistsPred256 l (mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hl))
      simp only [← integral_indicator polynomial_rings_le_lem_1280]
      refine Eq.trans (congrArg _ (funext fun g => ?_)) (integral_mul_left_eq_self _ r)
      have : S.q S.y (r • g • S.y) = S.q S.y (g • S.y) := by rw [← S.sumDef_142 r S.y (g • S.y), r1]
      classical
      simp only [indicator_apply, mem_ofPred_eq, mul_smul, r2, core_arithmetic_iff_lem_206 r r1, this]) (mem_ball_self one_pos)
  simpa only [zero_smul, integral_const_mul, integral_complex_ofReal] using this.symm

theorem MatrixLinearNs44.proj (J : S.MatrixLinearNs44 j w) (st : ∀ g, j g⁻¹ S.y = star (j g S.y)) (matrix_linear_mem_of_norm_lem_8 : ∀ x, Measurable fun g => j g⁻¹ x)
    (coreArithmeticDef_2748 : Continuous fun g : G => S.A (g • S.y)) (norm_exists_lem_166 : ∀ R, ∃ M, ∀ s z, S.q S.y (s • S.y) ≤ R → ‖j s z‖ ≤ M)
    (IsAbsExistsPred256 : ∀ l : ℂ, ‖l‖ = 1 → ∃ r : G, r • S.y = S.y ∧ ∀ x, S.A (r • x) = l • S.A x) {k : ℕ} {C ε ρ : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hρ : ∀ s ∈ I, 0 ≤ s → S.c * s < ρ) (matrixLinearDef_1086 : 0 ∈ I)
    (linear_recurrence_eq_lem_486 : Integrable (fun g : G => √(w (g • S.y) ^ k)) μ) (linear_recurrence_eq_lem_500 : 0 < ∫ g : G, w (g • S.y) ^ k ∂μ)
    (linear_recurrence_eq_lem_320 : ∫ g : G, √(w (g • S.y) ^ k) ∂μ ≤ C * ∫ g : G, w (g • S.y) ^ k ∂μ)
    (linear_recurrence_eq_lem_844 : ∫ g in {g | S.q S.y (g • S.y) ∈ I}ᶜ, √(w (g • S.y) ^ k) ∂μ ≤ ε * ∫ g : G, w (g • S.y) ^ k ∂μ)
    {Φ : G → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ u : X → ℂ, (∀ N (p : (Fin N → ℂ) → X) v r R, 0 < r →
      (∀ g, DifferentiableOn ℂ (fun a => j g (p a)) (ball v r)) → (∀ a ∈ ball v r, S.q S.y (p a) ≤ R) →
      DifferentiableAt ℂ (fun a => u (p a)) v) ∧ ∀ h : G, ‖u (h • S.y) / j h S.y ^ k‖ ≤ C ∧
      ((∀ g, Φ (h * g) = Φ g) → ∀ x, u (h • x) = j h x ^ k * u x) ∧ ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * ρ)) →
        (∀ g : G, S.q S.y (g • S.y) ∈ I → ‖Φ (h * g) * j g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖u (h • S.y) / j h S.y ^ k - ψ 0‖ ≤ δ + ε * (1 + ‖ψ 0‖) := by
  have wittSubspaceDef_1018 : w S.y = 1 := le_antisymm (J.polynomial_rings_lt_lem_158 _).2.1 (by simpa [S.primeDef] using (J.polynomial_rings_lt_lem_158 S.y).2.2)
  have matrixDef_798 : ∀ g : G, w (g • S.y) = ‖j g S.y‖⁻¹ ^ 2 := fun g => by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left ((J.norm_sum_eq_lem_28 g S.y).trans wittSubspaceDef_1018)
  have sq : ∀ g : G, √(w (g • S.y) ^ k) = ‖j g S.y‖⁻¹ ^ k := fun g => by
    rw [matrixDef_798, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  have mu : ∀ (h g : G) x, j (h * g)⁻¹ (h • x) * j h x = j g⁻¹ x := fun h g x => by rw [← J.mul, mul_inv_rev, inv_mul_cancel_right]
  have deriv_norm_integral_le_lem : ∀ g, ‖j g⁻¹ S.y‖ = ‖j g S.y‖ := fun g => by rw [st, norm_star]
  have IsSumEqZeroPred24 := Integrable.of_integral_ne_zero linear_recurrence_eq_lem_500.ne'
  have polynomial_rings_lt_lem_158 : ∀ g : G, 0 ≤ w (g • S.y) ^ k := fun g => pow_nonneg (J.polynomial_rings_lt_lem_158 _).1.le k
  generalize hW : ∫ g : G, w (g • S.y) ^ k ∂μ = W at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  have CoreArithmeticNs2152 : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 linear_recurrence_eq_lem_500.ne'
  have h_norm_hyp_138 := Complex.norm_of_nonneg linear_recurrence_eq_lem_500.le
  have T : ∀ h x, ∫ g, Φ g * (j g⁻¹ (h • x))⁻¹ ^ k ∂μ = j h x ^ k * ∫ g, Φ (h * g) * (j g⁻¹ x)⁻¹ ^ k ∂μ := fun h x => by
    rw [← integral_mul_left_eq_self _ h, ← integral_const_mul]
    refine congrArg _ (funext fun g => ?_)
    rw [← mu h g x, mul_left_comm, ← mul_pow, mul_inv_rev _ (j h x), mul_inv_cancel_left₀ (J.matrix_linear_ne_zero_of_matrix_lem_2 h x)]
  refine ⟨fun x => (∫ g, Φ g * (j g⁻¹ x)⁻¹ ^ k ∂μ) * (W : ℂ)⁻¹, fun N p v r R abelianHeightsDef_526 p1 p2 => ?_, fun h => ?_⟩
  · obtain ⟨M, hM⟩ := norm_exists_lem_166 R
    refine (polynomial_rings_prop_lem_12 (F := fun a g => Φ g * (j g⁻¹ (p a))⁻¹ ^ k) abelianHeightsDef_526 (fun x _ => (m.mul ((matrix_linear_mem_of_norm_lem_8 _).inv.pow_const k)).aestronglyMeasurable) (linear_recurrence_eq_lem_486.const_mul ((M * M) ^ k))
      (Eventually.of_forall fun g => ⟨(((p1 _).inv fun _ _ => J.matrix_linear_ne_zero_of_matrix_lem_2 _ _).pow k).const_mul _, fun a ha => ?_⟩)).mul_const _
    obtain ⟨s, e⟩ := S.tr (p a)
    obtain ⟨g, rfl⟩ : ∃ g', g = s * g' := ⟨s⁻¹ * g, by simp⟩
    have l := fun z => hM s z (e ▸ p2 a ha)
    have e1 := congrArg norm (mu s g S.y)
    have n1 := norm_pos_iff.2 (J.matrix_linear_ne_zero_of_matrix_lem_2 s S.y)
    have polynomial_rings_not_lem_24 := norm_pos_iff.2 (J.matrix_linear_ne_zero_of_matrix_lem_2 s (g • S.y))
    have convexMeasureDef_106 := norm_pos_iff.2 (J.matrix_linear_ne_zero_of_matrix_lem_2 (s * g)⁻¹ (p a))
    rw [norm_mul, deriv_norm_integral_le_lem, e] at e1
    rw [norm_mul, norm_pow, norm_inv, sq, ← mul_pow, J.mul s g, norm_mul, ← e1]
    refine (mul_le_of_le_one_left (by positivity) (b _)).trans (pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul (l S.y) (l (g • S.y)) polynomial_rings_not_lem_24.le (n1.le.trans (l _))) (by positivity))) k)
    field_simp
  simp only [T h S.y, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k (J.matrix_linear_ne_zero_of_matrix_lem_2 h S.y))]
  have sum_exists_of_lin_indep_lem : ∀ g, ‖Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k‖ ≤ √(w (g • S.y) ^ k) := fun g => by
    rw [norm_mul, norm_pow, norm_inv, deriv_norm_integral_le_lem, sq]
    exact mul_le_of_le_one_left (by positivity) (b _)
  refine ⟨?_, fun i x => by simp only [T h x, i, mul_assoc], fun ψ δ p1 p2 => ?_⟩
  · rw [← div_eq_mul_inv, norm_div, h_norm_hyp_138, div_le_iff₀ linear_recurrence_eq_lem_500]
    exact (norm_integral_le_of_norm_le linear_recurrence_eq_lem_486 (Eventually.of_forall sum_exists_of_lin_indep_lem)).trans linear_recurrence_eq_lem_320
  have polynomial_rings_le_lem_1280 : MeasurableSet {g : G | S.q S.y (g • S.y) ∈ I} := S.qc.measurable hI
  have f1 : Integrable (fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k) μ :=
    linear_recurrence_eq_lem_486.mono' ((m.comp (measurable_const_mul h)).mul ((matrix_linear_mem_of_norm_lem_8 S.y).inv.pow_const k)).aestronglyMeasurable
    (Eventually.of_forall sum_exists_of_lin_indep_lem)
  obtain ⟨a1, a2⟩ := integrable_integral_eq_of_tendsto_lem coreArithmeticDef_2748 IsSumEqZeroPred24 IsAbsExistsPred256 (fun r e g => by
    have e' := inv_smul_eq_iff.2 e.symm
    have := J.norm_sum_eq_lem_28 r⁻¹ S.y
    rw [e', wittSubspaceDef_1018, one_mul, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [matrixDef_798, matrixDef_798, ← deriv_norm_integral_le_lem, mul_inv_rev, J.mul, e', norm_mul, this, mul_one, deriv_norm_integral_le_lem]) hI h0 h1 hρ p1
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (p2 1 (by rwa [one_smul, S.primeDef]))
  have a3 := (norm_integral_le_of_norm_le (f := fun g => Φ (h * g) * (j g⁻¹ S.y)⁻¹ ^ k - ψ (S.A (g • S.y)) * (w (g • S.y) ^ k : ℝ))
    (IsSumEqZeroPred24.const_mul δ).restrict (ae_restrict_of_forall_mem polynomial_rings_le_lem_1280 fun g hg => by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (p2 g hg) (polynomial_rings_lt_lem_158 g))
      have : (j g⁻¹ S.y)⁻¹ = j g S.y * w (g • S.y) := by
        have := J.matrix_linear_ne_zero_of_matrix_lem_2 g S.y
        rw [st, matrixDef_798, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj', mul_inv, mul_inv_cancel_left₀ this]; rfl
      rw [this, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← sub_mul, norm_mul, Complex.norm_of_nonneg (polynomial_rings_lt_lem_158 g)])).trans
    (setIntegral_le_integral (IsSumEqZeroPred24.const_mul δ) (Eventually.of_forall fun g => mul_nonneg d0 (polynomial_rings_lt_lem_158 g)))
  have polynomial_rings_le_lem_1128 := (norm_integral_le_of_norm_le linear_recurrence_eq_lem_486.restrict (Eventually.of_forall sum_exists_of_lin_indep_lem)).trans linear_recurrence_eq_lem_844
  have polynomial_rings_le_lem_1056 := (norm_integral_le_of_norm_le (f := fun g : G => w (g • S.y) ^ k) linear_recurrence_eq_lem_486.restrict (Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (polynomial_rings_lt_lem_158 g)]
    exact Real.le_sqrt_self_iff.2 (pow_le_one₀ (J.polynomial_rings_lt_lem_158 _).1.le (J.polynomial_rings_lt_lem_158 _).2.1))).trans linear_recurrence_eq_lem_844
  have polynomial_rings_exists_lem_148 := congrArg Complex.ofReal ((integral_add_compl polynomial_rings_le_lem_1280 IsSumEqZeroPred24).trans hW)
  rw [integral_sub f1.restrict a1, a2, integral_const_mul, hW] at a3
  rw [← Complex.norm_real] at polynomial_rings_le_lem_1056
  have a7 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1056 (norm_nonneg (ψ 0))
  rw [← norm_mul] at a7
  rw [← div_eq_mul_inv, div_sub' CoreArithmeticNs2152, norm_div, h_norm_hyp_138, div_le_iff₀ linear_recurrence_eq_lem_500]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le a3 (norm_sub_le_of_le polynomial_rings_le_lem_1128 a7)).trans (le_of_eq (by ring)))
  rw [Complex.ofReal_add] at polynomial_rings_exists_lem_148
  linear_combination ψ 0 * polynomial_rings_exists_lem_148 - integral_add_compl polynomial_rings_le_lem_1280 f1
end IsMultiplicativeSpectrumPoint
end PureShimura.ConvexMeasureNs670
