import Proofs.MvPolynomial.MvpolyMatrixLinearMap16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F.aux_sym_10149
open Matrix Complex Filter Topology aux_sym_6671 aux_sym_6671.N aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.N.MatrixDetNs5 aux_sym_6671.N.MatrixTraceNs9 aux_sym_6671.N.AuxNs1064 Metric
open aux_sym_9078.AuxNs20 (aux_sym_8398)
variable {D : AuxStruct54} (aux_sym_1524 : N.auxDef_11238) {x₀ : aux_sym_3583 D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.AuxNs3719} {k M : ℕ} {ξ : Fin k → aux_sym_3583 D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (aux_sym_1032 : N.auxDef_13518) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {η : ℝ}
  (aux_sym_5940 : 0 < η) {Θ : (Fin a.m → ℂ) × aux_sym_3583 D.n ℂ → κ → ℂ}
  (aux_sym_5420 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (aux_sym_9945 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y →
    aux_sym_9078.aux_sym_5591 (Θ (fun j => aux_sym_9078.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem norm_le_lem_233 (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖aux_sym_833 a ℂ ((2 * M : ℂ) • z) + (2 * I) • aux_sym_135 y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : aux_sym_3583 D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => aux_sym_833 a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • aux_sym_135 p.2) (Continuous.continuousOn (by
        have := (aux_sym_833 a ℂ).continuous_of_finiteDimensional
        unfold aux_sym_135
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [sum_eq_lem_858, aux_sym_135, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include aux_sym_1524 h₀ aux_sym_1032 hM aux_sym_5940 aux_sym_5420 aux_sym_9945
include hξ in
theorem complex_norm_le_lem_99 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (aux_sym_8398 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → complexDef_122 D (G a ξ (P M r ζ)) x₀ y →
      aux_sym_9078.aux_sym_5591 (F (aux_sym_8398 ζ)) (θ y) := by
  obtain ⟨ψ, r₁, aux_sym_6612, hψ⟩ := aux_sym_18 aux_sym_1524 h₀ hξ aux_sym_1032 aux_sym_5940 (a := a) aux_sym_9945
  clear aux_sym_9945 aux_sym_1032
  refine ⟨min r₁ η, lt_min aux_sym_6612 aux_sym_5940, fun r aux_sym_6612 r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => aux_sym_6360 (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨aux_sym_1323, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, aux_sym_8398, sub_add_cancel]⟩
      rw [aux_sym_8398, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at aux_sym_1323 hu
    have l := fun i => complex_analytic_eq_of_norm_lem_2 (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := complex_analytic_iff_lem_4.2 analyticAt_id
    have e' : (fun i => aux_sym_6360 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => aux_sym_6360 (q (Fin.natAdd a.m i))) q :=
      complex_analytic_iff_lem_4.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      complex_analytic_iff_lem_4.1 fun j => analyticAt_const.mul (c _)
    refine (complex_analytic_iff_lem_4.2 ((aux_sym_5420 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (aux_sym_8407.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans aux_sym_1323)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at aux_sym_6691
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((aux_sym_76 aux_sym_1524 h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * aux_sym_8398 ζ (Fin.castAdd k j)) =
        fun j => aux_sym_9078.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [aux_sym_9078.ex, aux_sym_8398, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (aux_sym_67 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => aux_sym_6360 (aux_sym_8398 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, aux_sym_8398, sub_add_cancel] using (complex_analytic_eq_of_norm_lem_2 (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem aux_lem_33087 (sl : complexDef_172) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, AuxNs399 θ (aux_sym_8373 a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, complexDef_122 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, complexDef_122 D (G a ξ p) x₀ x → complexDef_122 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, aux_sym_6612, hr⟩ := complex_norm_le_lem_99 aux_sym_1524 h₀ hξ aux_sym_1032 hM aux_sym_5940 aux_sym_5420 aux_sym_9945
  obtain ⟨r, aux_sym_6612, r1⟩ := exists_between (lt_min aux_sym_6612 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ := hr r aux_sym_6612 r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := norm_le_lem_233 (a := a) hM B
  clear hr aux_sym_9945 aux_sym_5420 sl
  have aux_sym_4870 := aux_lem_22736 a aux_sym_1524 h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 aux_sym_6612), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    aux_sym_833 a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, complexDef_122 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ complexDef_122 D (G a ξ (P M r ζ)) x₀ (aux_sym_283 (G a ξ (P M r ζ)) x₀) ∧
      ‖aux_sym_283 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => of_subalgebra_complex_lem_10 a ξ (of_subalgebra_complex_lem_9 M r h).1 (of_subalgebra_complex_lem_9 M r h).2, fun _ => aux_sym_4870 _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => aux_sym_5369 q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, sum_eq_lem_858, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [aux_eq_lem_14879 M r ζ (congrFun h), aux_eq_lem_12250 a ξ aux_sym_1524, eq_of_complex_lem_381]
    rfl
  · obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := box hM e aux_sym_6612 r1.2.2.le ht
    exact ⟨fun j => ⟨(aux_sym_8407 j).1, (aux_sym_8407 j).2.trans (by linarith)⟩, fun i => (aux_sym_5404 i).trans c1, hc _ t _ aux_sym_6691 b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (continuous_lem_70 M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => aux_injective_lem_392 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((aux_sym_76 aux_sym_1524 h₀ hξ w' _ x).1 ((aux_sym_76 aux_sym_1524 h₀ hξ w _ x).2 u)) u)),
      fun y => aux_sym_4354 _ _ (box hM e' aux_sym_6612 r1.2.2.le ht).2.2.2 (aux_sym_3679 hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e aux_sym_6612 r1.2.2.le ht).1 j).1, (aux_sym_3679 hM e).2⟩
  · obtain ⟨ζ, e⟩ := aux_surjective_lem_36 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (aux_sym_76 aux_sym_1524 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := aux_sym_10726 aux_sym_1524 h₀ (aux_sym_4870 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ aux_sym_5940 aux_sym_5420 aux_sym_9945 in
theorem aux_mem_lem_2485 (sl : complexDef_172) (aux_sym_2926 : aux_sym_10117) (aux_sym_9945 : auxDef_4130) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.AuxNs3719) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (aux_sym_3583 D.n ℝ)), (∀ i, AuxNs399 θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := aux_sym_2926 D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, AuxNs399 θ (aux_sym_8373 a B s) by
    obtain ⟨η, aux_sym_5940, Θ, aux_sym_5420, m⟩ := aux_sym_9945 D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := aux_lem_33087 aux_sym_1524 (a.aux_sym_1588.2 hx) aux_sym_1032 hM aux_sym_5940 aux_sym_5420 m sl B
    exact ⟨s, nhdsWithin_mono _ a.aux_sym_1588.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.aux_sym_1588.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => aux_sym_8373 a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end aux_sym_4729.F.aux_sym_10149
