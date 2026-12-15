import Proofs.MatrixLinear.BMatrixLinear1460

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372 Filter Topology

variable {g r M : ℕ}

theorem norm_eq_lem_296 {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem log_le_of_prime_lem_18 {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem core_arithmetic_exists_of_coeff_deg_lem {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (log_le_of_prime_lem_18 hY) (abs_nonneg (Real.log b - Real.log a))]

def MatrixLinearNs104 (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) (Y : ℝ) (x : tensorLiouvilleDef_74 g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem witt_subspace_eq_lem_3332 {x y : tensorLiouvilleDef_74 g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : MatrixLinearNs104 𝒯 Y x) :
    MatrixLinearNs104 𝒯 Y y := by
  obtain ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (linear_recurrence_eq_lem_500 o) ha

theorem compact_exists_of_card_lem (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : tensorLiouvilleDef_74 g r M → ℂ} (h : MatrixLinearNs104 𝒯 Y x) : MatrixLinearNs104 𝒯 Y (s • x) :=
  witt_subspace_eq_lem_3332 (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem core_arithmetic_exists_of_compact_lem_2 {K : Set (tensorLiouvilleDef_74 g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, MatrixLinearNs2764 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, MatrixLinearNs104 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : tensorLiouvilleDef_74 g r M → ℂ}, Y ≤ Y' → MatrixLinearNs104 𝒯 Y x → MatrixLinearNs104 𝒯 Y' x := fun l ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩ =>
    ⟨⟨U, hU, linear_recurrence_eq_lem_486.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (linear_recurrence_eq_lem_500 o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, MatrixLinearNs104 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 linear_recurrence_eq_lem_486)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (linear_recurrence_eq_lem_500 o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (h_val_hyp_172 o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, core_arithmetic_le_lem_1694, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace CoreArithmeticNs104
variable (X : CoreArithmeticNs104)
include X

theorem core_arithmetic_prop_lem_2282 (hG : CoreArithmeticNs3170 g M c₀ 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (hy : MatrixLinearNs104 𝒯 Y (co M T)) : MatrixLinearNs104 𝒯 Y (co M (arithmeticAction γ.1 T)) := by
  have hM := hG.polynomial_rings_prop_lem_952.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, sum_eq_lem_1098⟩ := H T hT
  have hk : ∀ k, ‖co M (arithmeticAction γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [sum_eq_lem_1098, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (arithmeticAction γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    norm_eq_lem_296 (π o) (norm_nonneg _) fun c => hk (o, c)
  refine witt_subspace_eq_lem_3332 (norm_nonneg s) (norm_eq_lem_296 (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (tau_2 T) hT.2
  have hk' : ∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ₀.1 (tau_2 T)) (π' i)‖ = ‖s'‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [matrix_linear_eq_lem_7618 (X.polynomial_rings_mem_lem_578 h hT).1, matrix_linear_eq_lem_7618 hT.1, (X.combinatorics_graph_eq_lem_4640 h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.polynomial_rings_prop_lem_952).2.2.2.1 (tau_2 T) hT.2))
    ((norm_eq_lem_296 π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem log_abs_le_lem_200 (hG : CoreArithmeticNs3170 g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ absDef_574 g r, CombinatoricsGraphNs10 c₀ (tau_2 T) → ∀ Y, 2 ≤ Y →
    MatrixLinearNs104 𝒯 Y (co M T) → sumDef_590 (tau_2 T) ≤ C * Real.log Y ∧ ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have hL := log_le_of_prime_lem_18 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (matrix_linear_eq_lem_7618 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have polynomial_rings_not_lem_24 : ‖co M T‖ ≤ Y * C₁ := (linear_recurrence_eq_lem_500 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [matrix_linear_eq_lem_7618 hT.1]; exact d2 c) h_mem_hyp_2608)
  simp only [matrix_linear_eq_lem_7618 hT.1] at linear_recurrence_eq_lem_486
  have t1 : sumDef_590 (tau_2 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact core_arithmetic_exists_of_coeff_deg_lem (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (linear_recurrence_eq_lem_486.trans (mul_le_mul_of_nonneg_left (d3 U hU) h_mem_hyp_2608)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have matrix_linear_le_lem_512 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im)) * ‖convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o)‖ :=
      norm_eq_lem_296 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, combinatorics_graph_eq_lem_4734 hT, norm_mul, exp_norm_eq_lem_4, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, sqrtNormIntegralDef⟩ := hl _ hr (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o)
    generalize (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im = w at hb ⊢
    have u1 := core_arithmetic_exists_of_coeff_deg_lem (t := Real.pi * w) hδ hC₂ hY (n1.trans ((linear_recurrence_eq_lem_500 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right sqrtNormIntegralDef (Real.exp_pos _).le) h_mem_hyp_2608)))
    have core_arithmetic_eq_lem_20322 := core_arithmetic_exists_of_coeff_deg_lem (t := -(Real.pi * w) + -(C₂ * (1 + sumDef_590 (tau_2 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans polynomial_rings_not_lem_24)))
    rw [← e₂] at u1
    rw [← e₃] at core_arithmetic_eq_lem_20322
    have wittMvpolyPolyDef_84 : C₂ * (1 + sumDef_590 (tau_2 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases matrixDef_20 ((X.abelian_heights_eq_lem_2914 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (matrix_linear_le_lem_12 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (matrix_linear_le_lem_12 i))
    have a3 := abs_le.1 (hI (matrix_linear_le_lem_12 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem cont_compact_closed_exists_lem {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : ContinuousOn (arithmeticAction γ.1) (absDef_574 g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, matrix_linear_eq_lem_12938, -⟩ := X.abelian_heights_eq_lem_2914 g r
  have c0 : ContinuousOn (fun T : ArtinGaloisNs1088 (g + r) => arithmeticAction γ₀.1 (tau_2 T)) (absDef_574 g r) := by
    simp only [(X.sqrtNormIntegralDef g).1]
    exact ((X.sqrtNormIntegralDef g).2.2.2 _ ((X.sqrtNormIntegralDef g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.matrix_linear_eq_lem_6006 h e hT
  generalize toR (combinatoricsGraphDef_32 γ₀.1) = A
  generalize submoduleMatrixMatrixDef_2 (b.map Int.cast) = B
  generalize submoduleMatrixMatrixDef_2 ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have combinatoricsGraphDef_634 : Continuous fun v : MatrixLinearNs2262 g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have matrix_linear_prop_lem_1382 : Continuous fun v : MatrixLinearNs2262 g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((combinatoricsGraphDef_634.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul combinatoricsGraphDef_634)
  have matrix_linear_prop_lem_1058 : Continuous fun v : MatrixLinearNs2262 g r ℝ => (2 : ℝ)⁻¹ • matrixLinearDef_962 B (A * v) := matrix_linear_prop_lem_1382.const_smul (2 : ℝ)⁻¹
  have polynomial_rings_prop_lem_1164 : Continuous fun v : MatrixLinearNs2262 g r ℝ => C + (2 : ℝ)⁻¹ • matrixLinearDef_962 B (A * v) := continuous_const.add matrix_linear_prop_lem_1058
  have combinatoricsGraphDef_290 : Continuous fun v : MatrixLinearNs2262 g r ℝ => matrixMatrixDef_14 (C + (2 : ℝ)⁻¹ • matrixLinearDef_962 B (A * v)) := polynomial_rings_prop_lem_1164.matrix_map continuous_ofReal
  exact matrix_linear_eq_lem_12938.comp_continuousOn (c0.prodMk (((combinatoricsGraphDef_634.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (combinatoricsGraphDef_290.comp_continuousOn c1))))

theorem artin_galois_exists_of_abs_lem (hG : CoreArithmeticNs3170 g M c₀ 𝒯) (K : Set (tensorLiouvilleDef_74 g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, MatrixLinearNs2764 𝒯 x) :
    ∃ K' ⊆ absDef_574 g r, IsCompact K' ∧ ∀ T ∈ absDef_574 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) K' := by
  classical
  obtain ⟨Y, hY, h_step_hyp_17542⟩ := core_arithmetic_exists_of_compact_lem_2 hK hO
  obtain ⟨C, hC⟩ := X.log_abs_le_lem_200 (r := r) hG
  obtain ⟨G, hGf⟩ := X.combinatorics_graph_exists_lem_128 (g := g) (r := r) hG.polynomial_rings_prop_lem_952.1 (dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1)
  have linear_recurrence_eq_lem_476 : IsCompact ((fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => IsConvexMeasureExistsPred2 p.1 p.2.1 p.2.2) ''
      ({τ | CombinatoricsGraphNs10 c₀ τ ∧ sumDef_590 τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.val_mem_lem_44 g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => IsConvexMeasureExistsPred2 p.1 p.2.1 p.2.2) '' _ = K₀ at linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_486 : K₀ ⊆ absDef_574 g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.abelian_heights_eq_lem_2914 g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter MatrixLinearNs1276, arithmeticAction γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter MatrixLinearNs1276).isCompact_biUnion
    fun γ hγ => linear_recurrence_eq_lem_476.image_of_continuousOn ((X.cont_compact_closed_exists_lem (Finset.mem_filter.1 hγ).2).mono linear_recurrence_eq_lem_486), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.polynomial_rings_mem_lem_578 (Finset.mem_filter.1 hγ).2 (linear_recurrence_eq_lem_486 hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := compact_exists_of_card_lem hG.base.card s⁻¹ (h_step_hyp_17542 _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := (X.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hC _ m1 log_sum_prod_exists_lem Y hY (X.core_arithmetic_prop_lem_2282 hG h hT hy)
  obtain ⟨γ', g1, g2, coreArithmeticDef_2204⟩ := (hGf _ (X.matrix_linear_eq_lem_3084 h)).2
  have artin_galois_eq_lem_10278 := (hGf γ' g2).1 _ coreArithmeticDef_2204
  have artin_galois_eq_lem_1364 := ((X.combinatorics_graph_iff_lem_188 _).1 artin_galois_eq_lem_10278).1
  refine ⟨_, artin_galois_eq_lem_10278, arithmeticAction γ'.1 (arithmeticAction γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨log_sum_prod_exists_lem, mvpoly_poly_eq_lem_1986⟩, fun i j => mem_closedBall_zero_iff.2 (abelian_heights_eq_lem_2914 i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (val_fld_1812 i j) (polynomial_rings_eq_lem_4406 i j))), ((X.abelian_heights_eq_lem_2914 g r).1 _ m1).2.1⟩,
      ((X.abelian_heights_eq_lem_2914 g r).1 _ m1).1⟩
  · rw [← X.core_arithmetic_eq_lem_24950 artin_galois_eq_lem_1364 g2 m1, ← X.core_arithmetic_eq_lem_24950 (X.matrix_linear_eq_lem_10010 artin_galois_eq_lem_1364 g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.core_arithmetic_eq_lem_248]

theorem coreArithmeticDef_2492 : ConvexMeasureNs1604 := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.polynomial_rings_prop_lem_952.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.combinatorics_graph_iff_lem_188, X.combinatorics_graph_exists_lem_128 hG.polynomial_rings_prop_lem_952.1 h2, X.polynomial_rings_prop_of_mvpoly_poly_lem_702 hG, X.sum_exists_lem_6 hG, X.core_arithmetic_eq_lem_19028 hG, ?_,
    X.artin_galois_exists_of_abs_lem hG⟩
  · simp only [matrix_linear_eq_lem_7618 hT.1]
    exact hG.base.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.polynomial_rings_prop_lem_952.1 h2 (tau_2 T) hT.2).1 (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o))
    exact ⟨i, by rw [combinatorics_graph_eq_lem_4734 hT]; exact mul_ne_zero hi (torus_fourier_ne_zero_lem_4 _)⟩
  · obtain ⟨C, hC⟩ := X.log_abs_le_lem_200 (r := r) hG
    refine ⟨C, fun T hT U hU Y hY linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i j => ?_⟩
    obtain ⟨γ, h, m1, log_sum_prod_exists_lem, -⟩ := (X.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
    have := (hC _ m1 log_sum_prod_exists_lem Y hY (X.core_arithmetic_prop_lem_2282 hG h hT ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩)).2 i j
    rwa [(X.combinatorics_graph_eq_lem_4640 h e hT).2.2, Matrix.add_apply, add_im, matrixMatrixDef_14, Matrix.map_apply, ofReal_im, add_zero] at this

end CoreArithmeticNs104

theorem core_arithmetic_prop_lem_2790 (sqrtNormIntegralDef : ArtinGaloisNs94) (a2 : MatrixLinearNs2) (val_mem_lem_44 : PolynomialRingsNs1328) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (hf : MvpolyPolyIdealStruct148) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172)
    (law : TendstoIntegralStruct) : ConvexMeasureNs1604 := CoreArithmeticNs104.coreArithmeticDef_2492 ⟨sqrtNormIntegralDef, a2, val_mem_lem_44, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, hf, mvpoly_poly_eq_lem_1986, law⟩

end OptimalSubvarieties.B
