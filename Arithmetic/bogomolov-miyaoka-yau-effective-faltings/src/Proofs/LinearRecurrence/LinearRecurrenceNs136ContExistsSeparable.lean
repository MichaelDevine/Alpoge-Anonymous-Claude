import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs136
open _root_.Arithmetic2.MilnorWood.Order CoreArithmeticNs52 Complex

variable {k d : ℕ}

private theorem cont_exists_of_separable_lem (val_fld_6602 : CoreArithmeticStruct388) (hk : 0 < k) (u₀ : Plane k d)
    (z : ℂ × ℂ) (hsep : (u₀.F z.1).Separable) (witt_subspace_prop_of_mvpoly_poly_lem_138 : (u₀.F z.1).IsRoot z.2) :
    ∃ (g : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z.1 ∈ V ∧ ContinuousOn g V ∧ g z.1 = z.2 ∧
      ∀ T ∈ V, (u₀.F T).IsRoot (g T) := by
  obtain ⟨hcov, -⟩ := val_fld_6602 k d hk
  let p : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u₀, z.1), z.2), witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  obtain ⟨e, hpe, hfe⟩ := hcov.isLocalHomeomorphOn p (by exact hsep)
  have hep : e p = (u₀, z.1) := (congrFun hfe p).symm
  have h_step_hyp_27034 : ∀ q ∈ e.target, (e.symm q).1.1 = q := fun q hq =>
    (congrFun hfe (e.symm q)).trans (e.right_inv hq)
  have artin_galois_eq_lem_782 : Continuous fun T : ℂ => (u₀, T) := continuous_const.prodMk continuous_id
  refine ⟨fun T => (e.symm (u₀, T)).1.2, (fun T => (u₀, T)) ⁻¹' e.target,
    e.open_target.preimage artin_galois_eq_lem_782, ?_, ?_, ?_, ?_⟩
  · show (u₀, z.1) ∈ e.target
    rw [← hep]
    exact e.map_source hpe
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.comp artin_galois_eq_lem_782.continuousOn fun T hT => hT)
  · show (e.symm (u₀, z.1)).1.2 = z.2
    rw [← hep, e.left_inv hpe]
  · intro T hT
    have zmodDef_48 := (e.symm (u₀, T)).2
    rw [h_step_hyp_27034 _ hT] at zmodDef_48
    exact zmodDef_48

theorem linear_recurrence_prop_of_cont_separable_lem (val_fld_6602 : CoreArithmeticStruct388) (val_fld_4318 : IsCardEventuallyPred)
    (S : Frame k d) (u₀ : Plane k d) (A A' : ℝ) (B : ℂ) (b₀ : ℂ × ℂ → Fin k → ℂ) (hk : 0 < k)
    (hB : B.re ∈ Ioo A A') (hreg : ∀ T : ℂ, T.re ∈ Icc A A' → T ≠ B → (u₀.F T).Separable)
    (hb₀ : ∀ z ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem univ, ContinuousAt b₀ z) (h' : ℝ) (hh' : B.im < h') (c ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ x y : ℝ, x ∈ Ioo A A' → x ≠ B.re → (⟨x, y⟩ : ℂ) ∈ ball B ρ → ∀ j j',
      ¬(S.M u₀ A A' h').SameCycle j j' →
        c ≤ ‖b₀ (⟨x, y⟩, S.Y j' (u₀, x, y)) - b₀ (⟨x, y⟩, S.Y j (u₀, x, y))‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B}), ∀ z' ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B}),
      z'.1 = z.1 → z' ∉ connectedComponentIn (u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B})) z → c ≤ ‖b₀ z' - b₀ z‖ := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (S.low u₀)
  set h := min N (B.im - 1) with h_step_hyp_23056
  have h_eq_hyp_6446 : h < B.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h_ne_hyp_214 : ∀ x ∈ Icc A A', x ≠ B.re → ∀ y, MatrixLinearNs2330 u₀ x y := fun x hx hxB y =>
    hreg ⟨x, y⟩ hx fun hxy => hxB (by rw [← hxy])
  have hA : A ∈ Icc A A' := ⟨le_rfl, hB.1.le.trans hB.2.le⟩
  have hA' : A' ∈ Icc A A' := ⟨hB.1.le.trans hB.2.le, le_rfl⟩
  have hadm : ConvexMeasureNs1540 u₀ A A' h := ⟨hA.2, fun y => ⟨h_ne_hyp_214 A hA hB.1.ne y, h_ne_hyp_214 A' hA' hB.2.ne' y⟩,
    fun x hx => hreg ⟨x, h⟩ hx fun hxB => by
      have := congrArg Complex.im hxB
      simp only at this
      linarith⟩
  have hM : S.M u₀ A A' h = 1 := hN h (min_le_left _ _) A A' hadm
  obtain ⟨-, matrix_linear_le_lem_796⟩ := val_fld_4318 k d S u₀ A A' h h' B hk hB ⟨h_eq_hyp_6446, hh'⟩ fun x hx y hxy =>
    hreg ⟨x, y⟩ hx fun hxB => by
      subst hxB
      rcases hxy with hxy | hxy
      · exact hxy rfl
      · exact hxy.2 rfl
  have hr₀ : 0 < min ρ (min (B.re - A) (A' - B.re)) :=
    lt_min hρ (lt_min (by linarith [hB.1]) (by linarith [hB.2]))
  filter_upwards [matrix_linear_le_lem_796, Ioo_mem_nhdsGT hr₀] with r hr hrs
  have h_exp_norm_lt_hyp : r ≤ ρ := hrs.2.le.trans (min_le_left _ _)
  have hball : ∀ T ∈ ball B r, T.re ∈ Ioo A A' := by
    intro T hT
    have hle : |T.re - B.re| < r := by
      have := Complex.abs_re_le_norm (T - B)
      rw [mem_ball, dist_eq_norm] at hT
      simp only [Complex.sub_re] at this
      linarith
    have h1 : r ≤ B.re - A := hrs.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r ≤ A' - B.re := hrs.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hle
    constructor <;> linarith
  have key : ∀ (x y : ℝ) (Y Y' : ℂ), x ≠ B.re → ((⟨x, y⟩ : ℂ), Y) ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∉ connectedComponentIn (u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B})) ((⟨x, y⟩ : ℂ), Y) →
      c ≤ ‖b₀ ((⟨x, y⟩ : ℂ), Y') - b₀ ((⟨x, y⟩ : ℂ), Y)‖ := by
    intro x y Y Y' hx hY hY' hnot
    have hxs : x ∈ Ioo A A' := hball _ hY.1.1
    obtain ⟨hbij, -, -⟩ := S.line u₀ x y (h_ne_hyp_214 x (Ioo_subset_Icc_self hxs) hx)
    have hroots : ∀ Z, ((⟨x, y⟩ : ℂ), Z) ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B}) →
        Z ∈ (u₀.F ⟨x, y⟩).rootSet ℂ := fun Z IsConvexMeasureExistsPred82 =>
      (Polynomial.mem_rootSet_of_ne IsConvexMeasureExistsPred82.2.1.ne_zero).2 (by simpa using IsConvexMeasureExistsPred82.2.2)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (hroots Y hY)
    obtain ⟨j', -, hj'⟩ := hbij.surjOn (hroots Y' hY')
    subst hj hj'
    by_cases hc : (S.M u₀ A A' h').SameCycle j j'
    · refine absurd (hr x y j j' hY.1.1 hx ?_) hnot
      rw [hM, inv_one, one_mul, mul_one, ite_self]
      exact hc
    · exact hsep x y hxs hx (ball_subset_ball h_exp_norm_lt_hyp hY.1.1) j j' hc
  rintro ⟨⟨x, y⟩, Y⟩ hz ⟨T', Y'⟩ hz' heq hnot
  simp only at heq
  subst heq
  by_cases core_arithmetic_eq_of_has_deriv_lem_2 : x ≠ B.re
  · exact key x y Y Y' core_arithmetic_eq_of_has_deriv_lem_2 hz hz' hnot
  rw [not_ne_iff] at core_arithmetic_eq_of_has_deriv_lem_2
  set T : ℂ := ⟨x, y⟩ with hT
  obtain ⟨g, V, hVo, h_step_hyp_27640, matrix_linear_mem_lem_2216, h_eq_hyp_538, hgr⟩ :=
    cont_exists_of_separable_lem val_fld_6602 hk u₀ (T, Y) hz.2.1 hz.2.2
  obtain ⟨g', V', h_step_hyp_18086, h_subset_hyp_62, h_step_hyp_12582, h_step_hyp_27394, h_eq_hyp_7926⟩ :=
    cont_exists_of_separable_lem val_fld_6602 hk u₀ (T, Y') hz'.2.1 hz'.2.2
  have hUo : IsOpen (ball B r \ {B}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 ((hVo.inter h_step_hyp_18086).inter hUo) T ⟨⟨h_step_hyp_27640, h_subset_hyp_62⟩, hz.1⟩
  have h_eq_hyp_446 : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), ball T ε₀ ⊆ W → ContinuousOn f W → f T = Z →
      (∀ S ∈ W, (u₀.F S).IsRoot (f S)) → ∀ S ∈ ball T ε₀,
        (S, f S) ∈ connectedComponentIn (u₀.polynomial_rings_mem_of_has_deriv_deriv_lem (ball B r \ {B})) (T, Z) := by
    intro f W Z hW hf h_prime_spectrum_val_lt_hyp hfr S hS
    have hpre : IsPreconnected ((fun S => (S, f S)) '' ball T ε₀) :=
      (convex_ball T ε₀).isPreconnected.image _ ((continuousOn_id.prodMk hf).mono hW)
    refine hpre.subset_connectedComponentIn ⟨T, mem_ball_self hε₀, by simp [h_prime_spectrum_val_lt_hyp]⟩ ?_ ⟨S, hS, rfl⟩
    rintro _ ⟨S', hS', rfl⟩
    have hSU := (hsub hS').2
    exact ⟨hSU, hreg S' (Ioo_subset_Icc_self (hball S' hSU.1)) hSU.2, hfr S' (hW hS')⟩
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) ε₀, c ≤ ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖ := by
    intro ε hε
    have hmem : T + (ε : ℂ) ∈ ball T ε₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε.1]
      exact hε.2
    have h1 := h_eq_hyp_446 g V Y (fun S hS => (hsub hS).1.1) matrix_linear_mem_lem_2216 h_eq_hyp_538 hgr _ hmem
    have h2 := h_eq_hyp_446 g' V' Y' (fun S hS => (hsub hS).1.2) h_step_hyp_12582 h_step_hyp_27394 h_eq_hyp_7926 _ hmem
    have h_step_hyp_45116 : T + (ε : ℂ) = ⟨x + ε, y⟩ := by apply Complex.ext <;> simp [hT]
    rw [h_step_hyp_45116] at h1 h2 ⊢
    refine key (x + ε) y _ _ (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; linarith [hε.1]) (connectedComponentIn_subset _ _ h1)
      (connectedComponentIn_subset _ _ h2) fun core_arithmetic_prop_lem_2620 => hnot ?_
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq core_arithmetic_prop_lem_2620, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn hz'
  have matrixLinearDef_1242 : Tendsto (fun ε : ℝ => T + (ε : ℂ)) (𝓝 0) (𝓝 T) := by
    have : Continuous fun ε : ℝ => T + (ε : ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using this.tendsto 0
  have matrix_linear_exists_lem_288 : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), IsOpen W → T ∈ W → ContinuousOn f W → f T = Z →
      (T, Z) ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem univ → Tendsto (fun ε : ℝ => b₀ (T + ε, f (T + ε))) (𝓝 0) (𝓝 (b₀ (T, Z))) := by
    intro f W Z hW h_eq_hyp_5894 hf h_prime_spectrum_val_lt_hyp IsConvexMeasureExistsPred82
    subst h_prime_spectrum_val_lt_hyp
    have matrix_eq_lem_2288 : ContinuousAt (fun S => (S, f S)) T :=
      continuousAt_id.prodMk (hf.continuousAt (hW.mem_nhds h_eq_hyp_5894))
    have := (hb₀ _ IsConvexMeasureExistsPred82).tendsto.comp (matrix_eq_lem_2288.tendsto.comp matrixLinearDef_1242)
    simpa [Function.comp_def] using this
  have htend : Tendsto (fun ε : ℝ => ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖) (𝓝[>] 0)
      (𝓝 ‖b₀ (T, Y') - b₀ (T, Y)‖) :=
    (((matrix_linear_exists_lem_288 g' V' Y' h_step_hyp_18086 h_subset_hyp_62 h_step_hyp_12582 h_step_hyp_27394 ⟨trivial, hz'.2⟩).sub
      (matrix_linear_exists_lem_288 g V Y hVo h_step_hyp_27640 matrix_linear_mem_lem_2216 h_eq_hyp_538 ⟨trivial, hz.2⟩)).norm).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbound ε hε)

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs136
