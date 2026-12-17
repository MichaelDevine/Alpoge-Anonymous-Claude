import Proofs.Matrix.MatrixComplexDeriv24

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078 Filter Topology

variable {g r M : ℕ}

theorem norm_eq_of_complex_lem_31 {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem log_le_lem_324 {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem aux_le_lem_3273 {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (log_le_lem_324 hY) (abs_nonneg (Real.log b - Real.log a))]

def AuxNs327 (𝒯 : Finset (Finset (aux_sym_6119 g M))) (Y : ℝ) (x : aux_sym_3063 g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_sym_10269 {x y : aux_sym_3063 g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : AuxNs327 𝒯 Y x) :
    AuxNs327 𝒯 Y y := by
  obtain ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left aux_sym_5336 (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (aux_sym_5555 o) ha

theorem of_complex_card_lem_7 (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : aux_sym_3063 g r M → ℂ} (h : AuxNs327 𝒯 Y x) : AuxNs327 𝒯 Y (s • x) :=
  aux_sym_10269 (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem le_of_complex_compact_lem {K : Set (aux_sym_3063 g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, aux_sym_10349 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, AuxNs327 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : aux_sym_3063 g r M → ℂ}, Y ≤ Y' → AuxNs327 𝒯 Y x → AuxNs327 𝒯 Y' x := fun l ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩ =>
    ⟨⟨U, hU, aux_sym_5336.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (aux_sym_5555 o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, AuxNs327 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 aux_sym_5336)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (aux_sym_5555 o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (h_step_28263 o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, aux_sym_2778, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace aux_sym_190
variable (X : aux_sym_190)
include X

theorem aux_lem_19137 (hG : aux_sym_8606 g M c₀ 𝒯) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (hy : AuxNs327 𝒯 Y (co M T)) : AuxNs327 𝒯 Y (co M (aux_sym_47 γ.1 T)) := by
  have hM := hG.aux_sym_5190.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, aux_sym_4847⟩ := H T hT
  have hk : ∀ k, ‖co M (aux_sym_47 γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [aux_sym_4847, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (aux_sym_47 γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    norm_eq_of_complex_lem_31 (π o) (norm_nonneg _) fun c => hk (o, c)
  refine aux_sym_10269 (norm_nonneg s) (norm_eq_of_complex_lem_31 (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (aux_sym_358 T) hT.2
  have hk' : ∀ i, ‖aux_sym_9136 M (aux_sym_47 γ₀.1 (aux_sym_358 T)) (π' i)‖ = ‖s'‖ * ‖aux_sym_9136 M (aux_sym_358 T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [aux_eq_lem_8891 (X.aux_sym_9938 h hT).1, aux_eq_lem_8891 hT.1, (X.aux_eq_lem_12257 h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.aux_sym_5190).2.2.2.1 (aux_sym_358 T) hT.2))
    ((norm_eq_of_complex_lem_31 π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem log_le_lem_866 (hG : aux_sym_8606 g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ aux_sym_10858 g r, AuxNs143 c₀ (aux_sym_358 T) → ∀ Y, 2 ≤ Y →
    AuxNs327 𝒯 Y (co M T) → sumDef_219 (aux_sym_358 T) ≤ C * Real.log Y ∧ ∀ i j, |(aux_sym_9323 T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have h_step_33655 : 0 ≤ Y := by linarith
  have hL := log_le_lem_324 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (aux_eq_lem_8891 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have aux_sym_6544 : ‖co M T‖ ≤ Y * C₁ := (aux_sym_5555 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [aux_eq_lem_8891 hT.1]; exact d2 c) h_step_33655)
  simp only [aux_eq_lem_8891 hT.1] at aux_sym_5336
  have t1 : sumDef_219 (aux_sym_358 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact aux_le_lem_3273 (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (aux_sym_5336.trans (mul_le_mul_of_nonneg_left (d3 U hU) h_step_33655)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have aux_sym_838 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have aux_sym_2364 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(aux_sym_10135 (aux_sym_9323 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (aux_sym_10135 (aux_sym_9323 T) o).im)) * ‖aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ aux_sym_1403 o)‖ :=
      norm_eq_of_complex_lem_31 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, aux_eq_lem_12489 hT, norm_mul, aux_lem_1349, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, aux_sym_1247⟩ := hl _ hr (aux_sym_4028 T *ᵥ aux_sym_1403 o)
    generalize (aux_sym_10135 (aux_sym_9323 T) o).im = w at hb ⊢
    have u1 := aux_le_lem_3273 (t := Real.pi * w) hδ hC₂ hY (n1.trans ((aux_sym_5555 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right aux_sym_1247 (Real.exp_pos _).le) h_step_33655)))
    have aux_sym_8753 := aux_le_lem_3273 (t := -(Real.pi * w) + -(C₂ * (1 + sumDef_219 (aux_sym_358 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans aux_sym_6544)))
    rw [← e₂] at u1
    rw [← e₃] at aux_sym_8753
    have aux_sym_10939 : C₂ * (1 + sumDef_219 (aux_sym_358 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases aux_sym_382 ((X.aux_sym_9946 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (aux_sym_92 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (aux_sym_92 i))
    have a3 := abs_le.1 (hI (aux_sym_92 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem continuous_lem_168 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : ContinuousOn (aux_sym_47 γ.1) (aux_sym_10858 g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, aux_sym_10146, -⟩ := X.aux_sym_9946 g r
  have c0 : ContinuousOn (fun T : aux_sym_3628 (g + r) => aux_sym_47 γ₀.1 (aux_sym_358 T)) (aux_sym_10858 g r) := by
    simp only [(X.aux_sym_1247 g).1]
    exact ((X.aux_sym_1247 g).2.2.2 _ ((X.aux_sym_1247 g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.aux_sym_4863 h e hT
  generalize toR (aux_sym_345 γ₀.1) = A
  generalize aux_sym_4062 (b.map Int.cast) = B
  generalize aux_sym_4062 ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have aux_sym_10046 : Continuous fun v : aux_sym_8656 g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have aux_sym_6317 : Continuous fun v : aux_sym_8656 g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((aux_sym_10046.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul aux_sym_10046)
  have aux_sym_4986 : Continuous fun v : aux_sym_8656 g r ℝ => (2 : ℝ)⁻¹ • aux_sym_6869 B (A * v) := aux_sym_6317.const_smul (2 : ℝ)⁻¹
  have aux_sym_6327 : Continuous fun v : aux_sym_8656 g r ℝ => C + (2 : ℝ)⁻¹ • aux_sym_6869 B (A * v) := continuous_const.add aux_sym_4986
  have aux_sym_4544 : Continuous fun v : aux_sym_8656 g r ℝ => aux_sym_267 (C + (2 : ℝ)⁻¹ • aux_sym_6869 B (A * v)) := aux_sym_6327.matrix_map continuous_ofReal
  exact aux_sym_10146.comp_continuousOn (c0.prodMk (((aux_sym_10046.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (aux_sym_4544.comp_continuousOn c1))))

theorem aux_lem_241 (hG : aux_sym_8606 g M c₀ 𝒯) (K : Set (aux_sym_3063 g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, aux_sym_10349 𝒯 x) :
    ∃ K' ⊆ aux_sym_10858 g r, IsCompact K' ∧ ∀ T ∈ aux_sym_10858 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ aux_sym_1032 (aux_sym_5353 g r M) K' := by
  classical
  obtain ⟨Y, hY, h_step_15471⟩ := le_of_complex_compact_lem hK hO
  obtain ⟨C, hC⟩ := X.log_le_lem_866 (r := r) hG
  obtain ⟨G, hGf⟩ := X.finset_mem_lem_7 (g := g) (r := r) hG.aux_sym_5190.1 (dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1)
  have aux_sym_5270 : IsCompact ((fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_283 p.1 p.2.1 p.2.2) ''
      ({τ | AuxNs143 c₀ τ ∧ sumDef_219 τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.aux_sym_6329 g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.aux_sym_9946 g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_283 p.1 p.2.1 p.2.2) '' _ = K₀ at aux_sym_5270
  have aux_sym_5336 : K₀ ⊆ aux_sym_10858 g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.aux_sym_9946 g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter AuxNs3229, aux_sym_47 γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter AuxNs3229).isCompact_biUnion
    fun γ hγ => aux_sym_5270.image_of_continuousOn ((X.continuous_lem_168 (Finset.mem_filter.1 hγ).2).mono aux_sym_5336), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.aux_sym_9938 (Finset.mem_filter.1 hγ).2 (aux_sym_5336 hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := of_complex_card_lem_7 hG.base.card s⁻¹ (h_step_15471 _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := (X.aux_sym_9946 g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := hC _ m1 aux_sym_1112 Y hY (X.aux_lem_19137 hG h hT hy)
  obtain ⟨γ', g1, g2, aux_sym_8244⟩ := (hGf _ (X.aux_lem_7420 h)).2
  have aux_sym_10718 := (hGf γ' g2).1 _ aux_sym_8244
  have aux_sym_1654 := ((X.aux_iff_lem_897 _).1 aux_sym_10718).1
  refine ⟨_, aux_sym_10718, aux_sym_47 γ'.1 (aux_sym_47 γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨aux_sym_1112, aux_sym_8407⟩, fun i j => mem_closedBall_zero_iff.2 (aux_sym_9946 i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (aux_sym_3185 i j) (aux_sym_6691 i j))), ((X.aux_sym_9946 g r).1 _ m1).2.1⟩,
      ((X.aux_sym_9946 g r).1 _ m1).1⟩
  · rw [← X.aux_sym_10662 aux_sym_1654 g2 m1, ← X.aux_sym_10662 (X.aux_sym_7901 aux_sym_1654 g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.aux_sym_324]

theorem aux_sym_9404 : aux_sym_7922 := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.aux_iff_lem_897, X.finset_mem_lem_7 hG.aux_sym_5190.1 h2, X.aux_sym_6874 hG, X.aux_decl_321 hG, X.aux_sym_8220 hG, ?_,
    X.aux_lem_241 hG⟩
  · simp only [aux_eq_lem_8891 hT.1]
    exact hG.base.aux_sym_4076 _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.aux_sym_5190.1 h2 (aux_sym_358 T) hT.2).1 (aux_sym_4028 T *ᵥ aux_sym_1403 o))
    exact ⟨i, by rw [aux_eq_lem_12489 hT]; exact mul_ne_zero hi (aux_ne_zero_lem_866 _)⟩
  · obtain ⟨C, hC⟩ := X.log_le_lem_866 (r := r) hG
    refine ⟨C, fun T hT U hU Y hY aux_sym_5336 aux_sym_5555 i j => ?_⟩
    obtain ⟨γ, h, m1, aux_sym_1112, -⟩ := (X.aux_sym_9946 g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
    have := (hC _ m1 aux_sym_1112 Y hY (X.aux_lem_19137 hG h hT ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩)).2 i j
    rwa [(X.aux_eq_lem_12257 h e hT).2.2, Matrix.add_apply, add_im, aux_sym_267, Matrix.map_apply, ofReal_im, add_zero] at this

end aux_sym_190

theorem aux_lem_23803 (aux_sym_1247 : AuxNs459) (a2 : aux_sym_10) (aux_sym_6329 : aux_sym_6087) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (hf : auxDef_11671) (aux_sym_8407 : aux_sym_10729)
    (law : complexDef_571) : aux_sym_7922 := aux_sym_190.aux_sym_9404 ⟨aux_sym_1247, a2, aux_sym_6329, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, hf, aux_sym_8407, law⟩

end aux_sym_2832.B
