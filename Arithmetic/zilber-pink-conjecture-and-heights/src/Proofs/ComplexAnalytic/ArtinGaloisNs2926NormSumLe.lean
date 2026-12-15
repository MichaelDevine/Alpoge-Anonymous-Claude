import Proofs.PolynomialRings.ArtinGaloisNs2926MatrixLinearNs2450

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.ArtinGaloisNs2926
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.N.CoreArithmeticNs322 PureShimura.N.MatrixLinearNs2780 PureShimura.N.PolynomialRingsNs328 Metric
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644)
variable {D : PolynomialRingsNs280} (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) {x₀ : IsPolynomialRingsEqPred490 D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.MatrixLinearNs1498} {k M : ℕ} {ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (abelian_heights_le_lem_94 : N.IsAbsExistsPred366) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {η : ℝ}
  (val_fld_3528 : 0 < η) {Θ : (Fin a.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → κ → ℂ}
  (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (coreArithmeticDef_2634 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
    MatrixLinearNs2372.ConvexMeasureNs1122 (Θ (fun j => MatrixLinearNs2372.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem norm_sum_le_lem_118 (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖matrixMatrixDef_34 a ℂ ((2 * M : ℂ) • z) + (2 * I) • mvpoly_poly_eq_lem_10 y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : IsPolynomialRingsEqPred490 D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => matrixMatrixDef_34 a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • mvpoly_poly_eq_lem_10 p.2) (Continuous.continuousOn (by
        have := (matrixMatrixDef_34 a ℂ).continuous_of_finiteDimensional
        unfold mvpoly_poly_eq_lem_10
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [matrix_sum_eq_lem_182, mvpoly_poly_eq_lem_10, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include artinGaloisDef_260 h₀ abelian_heights_le_lem_94 hM val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634
include hξ in
theorem norm_abs_le_lem_106 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y →
      MatrixLinearNs2372.ConvexMeasureNs1122 (F (polynomial_rings_eq_lem_5644 ζ)) (θ y) := by
  obtain ⟨ψ, r₁, abelianHeightsDef_526, hψ⟩ := IsSuppAbsLePred artinGaloisDef_260 h₀ hξ abelian_heights_le_lem_94 val_fld_3528 (a := a) coreArithmeticDef_2634
  clear coreArithmeticDef_2634 abelian_heights_le_lem_94
  refine ⟨min r₁ η, lt_min abelianHeightsDef_526 val_fld_3528, fun r abelianHeightsDef_526 r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => matrixLinearDef_900 (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨witt_subspace_eq_lem_336, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, polynomial_rings_eq_lem_5644, sub_add_cancel]⟩
      rw [polynomial_rings_eq_lem_5644, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at witt_subspace_eq_lem_336 hu
    have l := fun i => polynomial_rings_eq_of_norm_lem_12 (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := core_arithmetic_iff_lem_476.2 analyticAt_id
    have e' : (fun i => matrixLinearDef_900 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => matrixLinearDef_900 (q (Fin.natAdd a.m i))) q :=
      core_arithmetic_iff_lem_476.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      core_arithmetic_iff_lem_476.1 fun j => analyticAt_const.mul (c _)
    refine (core_arithmetic_iff_lem_476.2 ((matrix_linear_eq_lem_6810 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (mvpoly_poly_eq_lem_1986.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans witt_subspace_eq_lem_336)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at polynomial_rings_eq_lem_4406
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * polynomial_rings_eq_lem_5644 ζ (Fin.castAdd k j)) =
        fun j => MatrixLinearNs2372.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [MatrixLinearNs2372.ex, polynomial_rings_eq_lem_5644, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (MatrixLinearNs14 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => matrixLinearDef_900 (polynomial_rings_eq_lem_5644 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, polynomial_rings_eq_lem_5644, sub_add_cancel] using (polynomial_rings_eq_of_norm_lem_12 (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem matrix_linear_eq_lem_13972 (sl : IsSumEventuallyPred8) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, ArtinGaloisNs78 θ (CoreArithmeticNs3092 a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ x → IsTensorLiouvilleMemPred2 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, abelianHeightsDef_526, hr⟩ := norm_abs_le_lem_106 artinGaloisDef_260 h₀ hξ abelian_heights_le_lem_94 hM val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634
  obtain ⟨r, abelianHeightsDef_526, r1⟩ := exists_between (lt_min abelianHeightsDef_526 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := hr r abelianHeightsDef_526 r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := norm_sum_le_lem_118 (a := a) hM B
  clear hr coreArithmeticDef_2634 matrix_linear_eq_lem_6810 sl
  have complex_analytic_eq_lem_432 := matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 abelianHeightsDef_526), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    matrixMatrixDef_34 a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, IsTensorLiouvilleMemPred2 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ (IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀) ∧
      ‖IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => matrix_linear_eq_lem_14042 a ξ (polynomial_rings_eq_lem_7300 M r h).1 (polynomial_rings_eq_lem_7300 M r h).2, fun _ => complex_analytic_eq_lem_432 _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => PolynomialRingsNs1186 q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, matrix_sum_eq_lem_182, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [convex_measure_eq_lem_6886 M r ζ (congrFun h), convex_measure_eq_lem_5582 a ξ artinGaloisDef_260, matrix_linear_eq_zero_lem_604]
    rfl
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := box hM e abelianHeightsDef_526 r1.2.2.le ht
    exact ⟨fun j => ⟨(mvpoly_poly_eq_lem_1986 j).1, (mvpoly_poly_eq_lem_1986 j).2.trans (by linarith)⟩, fun i => (polynomial_rings_eq_lem_3516 i).trans c1, hc _ t _ polynomial_rings_eq_lem_4406 b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (cont_eq_zero_lem_2 M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => inj_surj_eq_lem_2 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ w' _ x).1 ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ w _ x).2 u)) u)),
      fun y => MatrixLinearNs1124 _ _ (box hM e' abelianHeightsDef_526 r1.2.2.le ht).2.2.2 (sum_ne_zero_of_abs_lem hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e abelianHeightsDef_526 r1.2.2.le ht).1 j).1, (sum_ne_zero_of_abs_lem hM e).2⟩
  · obtain ⟨ζ, e⟩ := surj_norm_le_lem r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := witt_eq_of_prime_lem_20 artinGaloisDef_260 h₀ (complex_analytic_eq_lem_432 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634 in
theorem ComplexAnalyticStruct18 (sl : IsSumEventuallyPred8) (IsMvpolyPolyCardExistsPred10 : IsTensorLiouvilleExistsPred64) (coreArithmeticDef_2634 : IsAnalyticExpEventuallyPred) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.MatrixLinearNs1498) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ i, ArtinGaloisNs78 θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := IsMvpolyPolyCardExistsPred10 D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, ArtinGaloisNs78 θ (CoreArithmeticNs3092 a B s) by
    obtain ⟨η, val_fld_3528, Θ, matrix_linear_eq_lem_6810, m⟩ := coreArithmeticDef_2634 D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := matrix_linear_eq_lem_13972 artinGaloisDef_260 (a.matrix_linear_exists_lem_198.2 hx) abelian_heights_le_lem_94 hM val_fld_3528 matrix_linear_eq_lem_6810 m sl B
    exact ⟨s, nhdsWithin_mono _ a.matrix_linear_exists_lem_198.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.matrix_linear_exists_lem_198.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => CoreArithmeticNs3092 a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end PureShimuraBounds.F.ArtinGaloisNs2926
