import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 mem_of_complex_lem_128 aux_mem_lem_199)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open Function.Periodic
variable {D : AuxStruct54}

theorem aux_sym_1139 {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ AuxNs14, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem aux_sym_554 {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ AuxNs14, DifferentiableAt ℂ f u) (p : ∀ u ∈ AuxNs14, f (u + m) = f u)
    (b : ∀ u ∈ AuxNs14, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ AuxNs14, F (qParam m u) = f u := by
  have aux_sym_9551 : Function.Periodic (AuxNs14.indicator f) m := fun u => by
    have e : u + m ∈ AuxNs14 ↔ u ∈ AuxNs14 := by simp [AuxNs14]
    by_cases h : u ∈ AuxNs14
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ AuxNs14, DifferentiableAt ℂ (AuxNs14.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ AuxNs14 := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (AuxNs14.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' aux_sym_9551 u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm aux_sym_9551 (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := aux_sym_1139 hm h h0
    exact differentiableAt_cuspFunction hm.ne' aux_sym_9551 (d' u hu)

theorem aux_lem_215 {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem aux_sym_5201 {m : ℝ} (hm : 0 < m) {β : ℂ → aux_sym_3583 D.n ℝ} (mp : Set.MapsTo β AuxNs14 D.X)
    (aux_sym_5420 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) AuxNs14) (p : ∀ u ∈ AuxNs14, β (u + m) = β u) :
    ∃ β' : ℂ → aux_sym_3583 D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ AuxNs14, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := aux_sym_6753 D
  obtain ⟨G, -, hG⟩ := aux_sym_298.aux_sym_3719.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => aux_sym_554 (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 G _).comp (aux_sym_5420 u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ AuxNs14, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := aux_sym_1139 hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have aux_sym_1112 : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ aux_lem_215 c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (aux_sym_1112 q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 c.B.mulVecLin _).comp (a q h)) fun q h => (aux_sym_298.aux_sym_3719.aux_lem_31147 c (aux_sym_1112 q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.aux_sym_5420.1 _ (aux_sym_1112 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem aux_lem_24325 (n : ℕ) (B : ℝ) : {A : aux_sym_5046 n ℤ | aux_sym_5701 B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem aux_sym_10044 : auxDef_5406 := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp aux_sym_5420 m0 aux_sym_8421 p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ AuxNs14 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [AuxNs14] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have aux_sym_3415 := pos_of_mem_ball b
    exact aux_sym_3812 (mp (s (mem_ball_self aux_sym_3415))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg aux_sym_3415.le (by linarith))
      ((div_le_div_of_nonneg_left aux_sym_3415.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (aux_sym_5420.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := aux_lem_5444 (by positivity) (by positivity) (aux_lem_7241 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have aux_sym_9569 : ∀ n : ℕ, ∀ u ∈ AuxNs14, β (u + (n * m : ℕ)) = aux_sym_47 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (aux_sym_324 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (mem_of_complex_lem_128 u h _), ih, pow_succ']; exact (aux_sym_10662 _ _ _).symm
  have i0 := mp aux_mem_lem_199
  have rc : AuxNs3567 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, aux_sym_2778⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((aux_lem_24325 D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have aux_sym_3129 : 0 < y := lt_of_le_of_lt (by positivity) aux_sym_2778
    have aux_sym_1399 : (y : ℂ) * I ∈ AuxNs14 := by simpa [AuxNs14] using aux_sym_3129
    lift γ to D.aux_sym_5807 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (aux_lem_24325 D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := aux_lem_27914 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (aux_lem_24325 _ _).mem_toFinset.2 ((((((he _ (aux_sym_9938 γ (mp aux_sym_1399))).2 _ (aux_sym_9938 γ (mp (mem_of_complex_lem_128 _ aux_sym_1399 _)))).2 _ this).2 B' aux_sym_8407 aux_sym_6691
          (g2.trans aux_sym_5404)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [aux_sym_9569 j _ aux_sym_1399, Subgroup.coe_mul, Subgroup.coe_mul, aux_sym_10662, aux_sym_10662, Subgroup.coe_inv, aux_sym_3653])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.aux_sym_5807 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 aux_sym_8421 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have aux_sym_9551 : T = 1 → ∃ b, AuxNs6770 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, aux_sym_6438⟩ := aux_sym_5201 m1 mp aux_sym_5420 fun u hu => (p u hu).trans (h ▸ aux_sym_324 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => aux_sym_6438 _ (by simpa [AuxNs14] using h))⟩, ?_⟩
    have aux_sym_1323 := norm_qParam_lt_one m1 aux_mem_lem_199
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 aux_sym_1323)
    rw [aux_sym_6438 _ aux_mem_lem_199, sub_zero] at this
    refine aux_sym_3812 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (aux_lem_7241 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') aux_sym_8421 fun n => ?_).1, fun h => (aux_sym_9551 h).imp fun _ h => h.1,
    rc, p I aux_mem_lem_199 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have aux_sym_6544 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have aux_sym_1186 := norm_nonneg (β I)
    have aux_sym_9071 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (mem_of_complex_lem_128 _ aux_mem_lem_199 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) aux_sym_9071) ?_
      (le_trans (by linarith) aux_sym_9071)).2 _ (T ^ n).2 (aux_sym_9569 n I aux_mem_lem_199)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := aux_sym_9551 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [aux_sym_324]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end aux_sym_6671.aux_sym_4730.aux_sym_5800
