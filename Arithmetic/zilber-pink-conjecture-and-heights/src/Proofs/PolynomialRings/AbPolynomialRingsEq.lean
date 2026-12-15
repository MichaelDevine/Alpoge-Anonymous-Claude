import Proofs.MatrixLinear.AbCoreArithmeticEq
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExists
import Proofs.CombinatoricsGraph.CoreArithmeticNs2394ExpLe462

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix Complex PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.H Metric
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 polynomial_rings_exists_lem_188 card_exists_of_norm_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 matrix_iff_lem_2 core_arithmetic_le_lem_288)
variable {g : CoreArithmeticNs1034}

theorem polynomial_rings_eq_lem_86 (prod_eq_of_matrix_sum_lem : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiffOnDiffCardEqZeroPred) {k n : ℕ} {a b : MatrixLinearNs2678 g} {f : complexAnalyticDef_90 g → ℂ} {M : ℝ} {Z : Finset ℂ} (ha : a.IsAnalyticLtPred)
    (hf : DifferentiableOn ℂ f g.X) (s : CoreArithmeticNs908 MatrixLinearNs42 k a b) (hM : ∀ w ∈ g.X, ‖f w‖ ≤ M)
    (IsConvexMeasureExistsPred82 : ∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) (hn : n * 2 ^ k ≤ Z.card) :
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n := by
  obtain ⟨x, rfl, rfl, hx⟩ := s
  have h2 := fun (e : MatrixLinearNs2678 g) (o : e.IsAnalyticLtPred) => prod_eq_of_matrix_sum_lem (fun t => f (e.β t)) e.c e.R M o.1 (hf.comp o.2.1.differentiableOn o.2.2)
    fun t ht => hM _ (o.2.2 (closedBall_subset_ball (half_lt_self o.1) ht))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (ha.2.2 (mem_ball_self ha.1)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 _ ha).2 Z IsConvexMeasureExistsPred82 t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) M0)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hx i (by omega)
      have mvpoly_poly_eq_lem_1986 := a1.1
      have polynomial_rings_eq_lem_4406 := a2.1
      have polynomial_rings_eq_lem_3516 := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have polynomial_rings_exists_lem_690 := (abs_le.1 polynomial_rings_le_lem_1128).1
      have core_arithmetic_le_lem_4402 : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have val_fld_2500 := (h2 _ a1).1 _ (ih (j + 1) (by omega)) t core_arithmetic_le_lem_4402
      rw [← polynomial_rings_le_lem_1056 ⟨closedBall_subset_ball (by linarith) core_arithmetic_le_lem_4402, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (val_fld_2500.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  exact fun t ht => by simpa using h3 k 0 rfl t ht

theorem abelian_heights_le_lem_14 (c₀ n K : ℕ) : ∃ p c : ℕ, K ≤ p ∧ ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, hm⟩ := polynomial_rings_exists_lem_188 (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have matrixLinearDef_510 : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 ((d + 6) ^ c₀) c₀
  refine ⟨p, c, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have MatrixLinearNs1918 := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have PolynomialRingsNs1206 : 0 < E := by linarith
  have witt_subspace_eq_lem_336 := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have ConvexMeasureNs1902 : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 ConvexMeasureNs1902)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have polynomial_rings_le_lem_1128 : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 ConvexMeasureNs1902, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 ConvexMeasureNs1902)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (matrixLinearDef_510.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)

theorem mvpolyPolySuppDef_90 : IsPolynomialRingsEqPred1274 := fun core_arithmetic_le_lem_6338 prod_eq_of_matrix_sum_lem eq ch matrix_linear_iff_of_submodule_lem_24 sum_exists_lem_330 matrix_linear_eq_lem_6368 D c₀ => by
  obtain ⟨IsSumEqPred54, hE⟩ := eq D
  obtain ⟨cH, hH⟩ := ch D
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := matrix_linear_iff_of_submodule_lem_24 D
  obtain ⟨cF, hF⟩ := sum_exists_lem_330 D
  obtain ⟨c₂, h₂⟩ := matrix_linear_eq_lem_6368 D
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  obtain ⟨p, c, hp, hn⟩ := abelian_heights_le_lem_14 c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (IsSumEqPred54 + 1) * (mvpoly_poly_eq_lem_1628 + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, norm_le_lem_740⟩ hb => ?_⟩
  obtain ⟨J, Q, CoreArithmeticNs3418, h_le_hyp_11868, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := hn Y a.R hY hR
  have absDef_436 : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394.exp_exists_lem_6 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have CoreArithmeticNs3744 : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (IsSumEqPred54 + 1) ≤ p := by nlinarith [Nat.zero_le (K * (IsSumEqPred54 + 1) * mvpoly_poly_eq_lem_1628)]
  have p2 : K ≤ K * (IsSumEqPred54 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have SchemesCurvesNs650 : 2 ≤ E ^ p := E2.trans (CoreArithmeticNs3744 (by omega))
  have MatrixLinearNs1918 := ok.1
  have MatrixLinearNs766 : ∀ {b : MatrixLinearNs2678 g}, b.IsAnalyticLtPred → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have matrix_eq_zero_lem_168 : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → CoreArithmeticNs908 MatrixLinearNs42 j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (IsSumEqPred54 + 1)) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, R.pt false (b.β t) = arithmeticAction γ (R.pt false (a.β a.c)) →
        AbelianHeightsNs314 (E ^ p) γ.1 ∧ AbelianHeightsNs314 (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (MatrixLinearNs766 ok _ cc)).1).2 _ (R.mem false _ (MatrixLinearNs766 o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (CoreArithmeticNs3744 K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (absDef_436 j h)) (c0 ▸ hb.trans (CoreArithmeticNs3744 K1))
    have l := Nat.mul_le_mul_left K IsSumEqPred54.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (artin_galois_le_lem_50 · (up (l.trans p1))) (artin_galois_le_lem_50 · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := matrix_eq_zero_lem_168 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, AbelianHeightsNs314 (E ^ p) v ∧ ∃ U N, IsComplexAnalyticMemPred8 D U (R.pt false (a.β (j / Q))) ∧ D.MatrixLinearNs80 U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := norm_le_lem_740 j Q CoreArithmeticNs3418 (h.le.trans h_le_hyp_11868) (by linarith [le j h])
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((core_arithmetic_le_lem_6338 D U _ (abelian_heights_eq_lem_404 a1)).2.1 N).1 a3
    refine ⟨v, artin_galois_le_lem_50 ((hP U _ N v (abelian_heights_eq_lem_404 a1) core_arithmetic_eq_lem_15176).1 _ (E2.trans (CoreArithmeticNs3744 (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ polynomial_rings_le_lem_1608),
      U, N, ⟨a1, a2⟩, core_arithmetic_eq_lem_15176, polynomial_rings_le_lem_1128.trans convexMeasureDef_106⟩
    rw [← pow_mul]
    exact mul_le_mul polynomial_rings_le_lem_1128 (up ((Nat.mul_le_mul_left _ mvpoly_poly_eq_lem_1628.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans polynomial_rings_le_lem_1128)
  choose! v core_arithmetic_eq_lem_15176 using key
  obtain ⟨w, P, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ (w : CoreArithmeticNs1920 D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    card_exists_of_norm_lem J v _ _ (by linarith) (by positivity) (fun j h => (core_arithmetic_eq_lem_15176 j h).1) polynomial_rings_not_lem_24
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) witt_subspace_eq_lem_336))
  obtain ⟨h_step_hyp_63304, rfl⟩ := core_arithmetic_exists_lem_182 i hi
  obtain ⟨polynomial_rings_eq_lem_3516, U, N, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := core_arithmetic_eq_lem_15176 i h_step_hyp_63304
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i h_step_hyp_63304))
  have mvpoly_poly_det_exists_lem_2 := (hP U _ N _ (abelian_heights_eq_lem_404 u1.1) core_arithmetic_eq_lem_20322).2.1
  obtain ⟨Φ, hΦ⟩ := hF (submoduleDef_244 (v i))
  have linear_recurrence_eq_lem_486 : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have linear_recurrence_eq_lem_500 := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (absDef_436 _ linear_recurrence_eq_lem_486)).trans (up (p2.trans p1))
  have linear_recurrence_eq_lem_320 : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨core_arithmetic_eq_lem_20322.1, fun a => ⟨_, core_arithmetic_eq_lem_20322.2 a⟩⟩, wittMvpolyPolyDef_84, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (mvpoly_poly_det_exists_lem_2 _).1
    (h₂ Γ _ 𝒯 A _ F gen SchemesCurvesNs650 ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (matrix_eq_zero_lem_168 k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (MatrixLinearNs766 ok _ cc)).2 γ)) polynomial_rings_eq_lem_3516 _ τ
      ((h0 _ (nb i h_step_hyp_63304)).1.trans (up p1)) ((mvpoly_poly_det_exists_lem_2 _).2 (abelian_heights_eq_lem_404 u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at SchemesCurvesNs650
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (MatrixLinearNs766 ok _ (nb i h_step_hyp_63304))).2 γ
    change AbelianHeightsNs314 _ (complexAnalyticDef_62 (arithmeticAction (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (arithmeticAction (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ SchemesCurvesNs650).2 ((matrix_eq_zero_lem_168 _ _ linear_recurrence_eq_lem_486 s _ (nb i h_step_hyp_63304)).1.trans (up p1)) fun b x y =>
      polynomial_rings_eq_lem_86 prod_eq_of_matrix_sum_lem (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne')).1 h)⟩) ok
        (fun z h => (MatrixLinearNs2372.Count2.mvpoly_poly_eq_lem_776 _ z (PureShimura.N.CoreArithmeticNs322.core_arithmetic_iff_lem_476.2 (R.matrix_linear_eq_lem_6810 false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ SchemesCurvesNs650).1 (matrix_iff_lem_2.2 polynomial_rings_eq_lem_3516) b x y) (fun z h => ?_) ?_ _ (nb i h_step_hyp_63304)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := core_arithmetic_exists_lem_182 j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := core_arithmetic_eq_lem_15176 j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (abelian_heights_eq_lem_404 r1.1) r2).2.1 _).2 (abelian_heights_eq_lem_404 r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at SchemesCurvesNs650 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 witt_subspace_eq_lem_336
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ witt_subspace_eq_lem_336
      rw [pow_succ B 3, pow_succ B 2]
      gcongr

end PureShimura.MatrixLinearNs1216.Ab
