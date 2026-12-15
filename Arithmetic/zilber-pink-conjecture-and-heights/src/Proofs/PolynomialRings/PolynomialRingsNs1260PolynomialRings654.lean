import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.PolynomialRings.PolynomialRingsNs1260CombinatoricsGraphLe
import Proofs.ComplexAnalytic.PolynomialRingsNs1260CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.PolynomialRingsNs1260CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 ConvexMeasureNs1758 IsConvexMeasureLePred100 CoreArithmeticNs586 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 complex_analytic_mem_lem_108 analytic_mem_lem_2 complex_analytic_le_lem_44 prime_dvd_of_exp_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open PureShimuraBounds.ArtinGaloisNs2270 (IsMvpolyPolyCardExistsPred10)
variable {D : PolynomialRingsNs280} {c c₀ c₁ c₂ c₃ c₄ h_step_hyp_20200 C : ℕ}
open Function.Periodic
def polynomialRingsDef_654 := IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyExpExistsPred14 => h
def polynomialRingsDef_752 (D : PolynomialRingsNs280) := IsMvpolyPolyCardExistsPred10 fun h : complexAnalyticDef_104 => det_eq_lem_278 h D
def polynomialRingsDef_556 (D : PolynomialRingsNs280) := IsMvpolyPolyCardExistsPred10 fun h : IsAnalyticExistsPred10 => h D
def polynomialRingsDef_114 (D : PolynomialRingsNs280) (c₀ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyExistsPred34 => h D c₀

theorem polynomial_rings_eq_lem_402 (two : IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.ComplexAnalyticNs108.MeasurableExpNormStruct => h) C) : IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred8 => h) (6 * C + 10) := by
  classical
  have matrix_linear_le_lem_2338 := MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_5776 MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_eq_lem_5314
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_
  have IsNormLePred22 : ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_analytic_mem_lem_96 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_linear_eventually_lem_124 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_linear_eventually_lem_124]
  let act := mvpolyPolyDef_496 hc hH b o
  let el : matrix_linear_eventually_lem_124 S b o Set.univ → MatrixLinearNs2678 g := fun p => ⟨p.1.1, infDist p.1.1 (polynomial_rings_eq_lem_776 h b o), fun t => (σ p.1 t).1⟩
  let r : matrix_linear_eventually_lem_124 S b o Set.univ → matrix_linear_eventually_lem_124 S b o Set.univ → Prop := fun p q =>
    CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_linear_eventually_lem_124 S b o Set.univ) s, CoreArithmeticNs908 (CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o)) k x.1.1 s →
      ∃ y : matrix_linear_eventually_lem_124 S b o Set.univ, y.1.1 = s ∧ CoreArithmeticNs908 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, combinatorics_graph_iff_lem_272.1 hs, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.complex_analytic_mem_lem_6 hP hn)⟩, rfl, combinatorics_graph_iff_lem_448.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, val_fld_5822, -, val_fld_5644⟩ := h_step_hyp_10712 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_linear_eventually_lem_124 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) val_fld_5822, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_linear_eventually_lem_124 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := matrix_linear_le_lem_2338 Γ (matrix_linear_eventually_lem_124 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_le_hyp_15186 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' IsNormLePred22 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := val_fld_5644 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨CoreArithmeticNs3954, G2⟩ := key
  have adj : ∀ x y, r x y → MatrixLinearNs42 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, CoreArithmeticNs908 r k f₀ (γ • x) → CoreArithmeticNs908 MatrixLinearNs42 (k + 1) (el f₀) ((el x).matrix_linear_eq_lem_120 γ.1) :=
    fun k γ x a => combinatorics_graph_iff_lem_448.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (CoreArithmeticNs3954.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : TensorLiouvilleUltraNs g e => complexAnalyticDef_36 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
theorem polynomial_rings_eq_lem_854 (two : IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.ComplexAnalyticNs108.MeasurableExpNormStruct => h) C) : polynomialRingsDef_654 (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 =>
  polynomial_rings_eq_lem_402 two g d e h S Γ b o ρ Y hc (complex_analytic_prop_of_mvpoly_poly_lem hc) a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 (matrixLinearDef_1552 g d e h Δ S Γ b o hc (complex_analytic_prop_of_mvpoly_poly_lem hc) hS h1 h2)
theorem polynomial_rings_eq_lem_254 (h : PureShimuraBounds.H.coreArithmeticDef_490 D c) : polynomialRingsDef_752 D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact matrix_linear_eq_lem_4676 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.matrix_linear_eq_lem_6810 j).comp ha.2.1 ha.2.2) t b)
theorem polynomial_rings_eq_lem_4034 (hc : PureShimuraBounds.H.coreArithmeticDef_490 D c) : polynomialRingsDef_556 D (6 * c) := by
  have un := core_arithmetic_eq_lem_12564
  obtain ⟨c', he⟩ := matrix_linear_le_lem_506 D
  refine fun m β T mp matrix_linear_eq_lem_6810 m0 matrix_linear_lt_lem_352 p => ?_
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ MatrixLinearNs4 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [MatrixLinearNs4] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have IsPolynomialRingsExistsPred146 := pos_of_mem_ball b
    exact matrix_linear_eq_lem_4676 (mp (s (mem_ball_self IsPolynomialRingsExistsPred146))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg IsPolynomialRingsExistsPred146.le (by linarith))
      ((div_le_div_of_nonneg_left IsPolynomialRingsExistsPred146.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (matrix_linear_eq_lem_6810.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := complex_analytic_eq_lem_154 (by positivity) (by positivity) (matrix_linear_le_lem_556 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have tensorPower : ∀ n : ℕ, ∀ u ∈ MatrixLinearNs4, β (u + (n * m : ℕ)) = arithmeticAction (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (core_arithmetic_eq_lem_248 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (complex_analytic_mem_lem_108 u h _), ih, pow_succ']; exact (core_arithmetic_eq_lem_24950 _ _ _).symm
  have i0 := mp analytic_mem_lem_2
  have rc : CombinatoricsGraphNs544 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, core_arithmetic_le_lem_1694⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((discr_abs_eq_lem D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have sumDef_200 : 0 < y := lt_of_le_of_lt (by positivity) core_arithmetic_le_lem_1694
    have IsMatrixLinearExistsPred62 : (y : ℂ) * I ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using sumDef_200
    lift γ to D.core_arithmetic_eq_of_matrix_lem_476 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (discr_abs_eq_lem D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := complex_analytic_eq_lem_864 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (discr_abs_eq_lem _ _).mem_toFinset.2 ((((((he _ (polynomial_rings_mem_lem_578 γ (mp IsMatrixLinearExistsPred62))).2 _ (polynomial_rings_mem_lem_578 γ (mp (complex_analytic_mem_lem_108 _ IsMatrixLinearExistsPred62 _)))).2 _ this).2 B' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
          (g2.trans polynomial_rings_eq_lem_3516)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [tensorPower j _ IsMatrixLinearExistsPred62, Subgroup.coe_mul, Subgroup.coe_mul, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, Subgroup.coe_inv, matrix_linear_eq_lem_4446])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.core_arithmetic_eq_of_matrix_lem_476 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 matrix_linear_lt_lem_352 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have combinatorics_graph_eq_lem_5482 : T = 1 → ∃ b, MatrixLinearNs2860 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := convex_measure_exists_lem_240 m1 mp matrix_linear_eq_lem_6810 fun u hu => (p u hu).trans (h ▸ core_arithmetic_eq_lem_248 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => polynomial_rings_le_lem_1128 _ (by simpa [MatrixLinearNs4] using h))⟩, ?_⟩
    have witt_subspace_eq_lem_336 := norm_qParam_lt_one m1 analytic_mem_lem_2
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 witt_subspace_eq_lem_336)
    rw [polynomial_rings_le_lem_1128 _ analytic_mem_lem_2, sub_zero] at this
    refine matrix_linear_eq_lem_4676 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (matrix_linear_le_lem_556 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') matrix_linear_lt_lem_352 fun n => ?_).1, fun h => (combinatorics_graph_eq_lem_5482 h).imp fun _ h => h.1,
    rc, p I analytic_mem_lem_2 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have polynomial_rings_not_lem_24 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have convexMeasureDef_106 := norm_nonneg (β I)
    have polynomial_rings_le_lem_1608 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) polynomial_rings_le_lem_1608) ?_
      (le_trans (by linarith) polynomial_rings_le_lem_1608)).2 _ (T ^ n).2 (tensorPower n I analytic_mem_lem_2)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := combinatorics_graph_eq_lem_5482 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [core_arithmetic_eq_lem_248]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2
theorem polynomial_rings_le_lem_1454 (c₁ C c₀ : ℕ) : IsMvpolyPolyCardExistsPred10 (fun _ : True => complex_analytic_le_lem_44 c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem complex_analytic_eq_lem_924 (core_arithmetic_eq_lem_7086 : ComplexAnalyticNs6.MatrixZmodStruct) (ind : MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct) (bp : IsMvpolyPolyCardExistsPred10 (fun h : MatrixLinearNs2372.ComplexAnalyticNs108.MatrixLinearNs1156 => h) c₁) (short : polynomialRingsDef_654 C) (ch : PureShimuraBounds.H.coreArithmeticDef_244 D c₂)
    (hf : polynomialRingsDef_752 D c₃) (prod_eq_lem_506 : polynomialRingsDef_556 D c₄) (hc : IsMvpolyPolyCardExistsPred10 (fun _ : True => complex_analytic_le_lem_44 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    polynomialRingsDef_114 D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX log_height_finrank_log_le_lem_8 hz hS hcon h4 hO hA => ?_
  have hH := complex_analytic_prop_of_mvpoly_poly_lem hS
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_45128, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_le_hyp_12146, hV2, hV4, h_le_hyp_1582⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_step_hyp_39882 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have core_arithmetic_ne_zero_lem_70 : 0 ≤ c₄ * (2 * Z) := by positivity
    have matrix_linear_le_lem_512 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 polynomial_rings_not_lem_24 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_exp_le_hyp_92 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have prop_fld_1940 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact exp_le_lem_636 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (complexAnalyticDef_36 γ p.2.1) = arithmeticAction (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', CoreArithmeticNs908 MatrixLinearNs42 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_step_hyp_7150).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_step_hyp_7150).1 a' s).1.1).le) j
  obtain ⟨h_poly_hyp_58, h₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := sum_ne_zero_of_abs_lem hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := matrix_linear_le_of_matrix_lem_2 _ d e _ S Γ X r y hS hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, t, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have matrix_linear_eq_lem_662 := complex_analytic_eq_lem_864 (R.ρ j γ) (hf g R a'' mvpoly_poly_eq_lem_1986 t polynomial_rings_eq_lem_3516 j)
    rw [polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690, ← hact _ hq', ← hact _ hq, ← e0] at matrix_linear_eq_lem_662
    rw [e1]
    exact matrix_linear_eq_lem_4676 (hm _ h₀ j) (hm _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq) j) prop_fld_1940 (complex_analytic_eq_lem_154 (by positivity) (by positivity) e2 matrix_linear_eq_lem_662)
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  have hM := fun i j => prod_eq_lem_506 (convex_measure_exists_lem_240 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.matrix_linear_eq_lem_6810 j).comp (analytic_eq_lem_42 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_step_hyp_7150, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_step_hyp_45128 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_le_hyp_11174 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I analytic_mem_lem_2
    obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← matrix_det_prod_eq_lem_48 _ _ _ (hH _ hq), complex_analytic_mem_lem_64 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (complexAnalyticDef_36 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact matrix_linear_eq_lem_4676 (hs₀ j) (polynomial_rings_mem_lem_578 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (prop_fld_1940.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ h_le_hyp_11174)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 polynomial_rings_not_lem_24)⟩
  · have h_step_hyp_59778 := hm _ ((hβ i).2 I analytic_mem_lem_2) j
    have hp : ((convex_measure_exists_lem_240 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact exp_le_lem_636 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨matrix_linear_eq_lem_4676 (hs₀ j) (polynomial_rings_mem_lem_578 _ (hs₀ j)) hVW (complex_analytic_eq_lem_154 (by positivity) hV0 (complex_analytic_eq_lem_154 hV0 hV0 (h_step_hyp_9710 i j) (matrix_linear_eq_lem_4676 h_step_hyp_59778
      (polynomial_rings_mem_lem_578 _ h_step_hyp_59778) hp (hM i j).2.2.2.1)) (complex_analytic_eq_lem_864 _ (matrix_linear_le_lem_556 (h_step_hyp_9710 i j)))), fun b hb => matrix_linear_eq_lem_4676 (hs₀ j) hb.1 h_exp_le_hyp_92
      (complex_analytic_eq_lem_154 hV0 hV0 (h_step_hyp_9710 i j) (matrix_linear_eq_lem_4676 h_step_hyp_59778 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
