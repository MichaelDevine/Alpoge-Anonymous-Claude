import Proofs.ComplexAnalytic.ComplexAnalyticNs172PolynomialRingsNs2228
import Proofs.ComplexAnalytic.ComplexAnalyticNs172NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs172
open PureShimura PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260 Matrix Complex Metric Function
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrixLinearDef_806)

def MatrixLinearNs1452 {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem zmodZmodDef {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have combinatorics_graph_eq_lem_5482 : ∀ j, Periodic ((IsPolynomialRingsExistsPred124 (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ IsPolynomialRingsExistsPred124 (3 / 4) a ↔ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have core_arithmetic_ne_zero_lem_632 := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (combinatorics_graph_eq_lem_5482 j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ IsPolynomialRingsExistsPred124 (3 / 4) a from fun j => by simpa using u j)] at core_arithmetic_ne_zero_lem_632
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, core_arithmetic_ne_zero_lem_632⟩

theorem matrix_linear_not_lem (H : PolynomialRingsNs2228) : MvpolyPolyPrimeStruct46 := by
  intro D M R R' a q y T N G G' S₀ S₁ polynomial_rings_eq_lem_2166 convex_measure_exists_lem_240 b nil eT finrankDef_12 fl
  have c0 : ∀ j, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (ArtinGaloisNs2422.matrix_sum_eq_lem_132 D.L (Rat.castHom ℂ) (N j)).symm
  have matrix_linear_mem_lem_616 : ∀ u v w, ad D.L ℂ (sumDef_266 N u) * ad D.L ℂ (sumDef_266 N v) * ad D.L ℂ (sumDef_266 N w) = 0 := fun u v w => by
    simp only [sumDef_266, L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have subsetLogPrice : ∀ j ζ, sumDef_266 N (Pi.single j ζ) = ζ • mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j)) := fun j ζ => by simp [sumDef_266, Pi.single_apply]
  have matrix_linear_le_lem_238 : ∀ Z u, mvpoly_poly_eq_lem_10 Z = sumDef_266 N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.matrix_eq_lem_400 Z).symm, e, matrix_linear_mem_lem_616])
  obtain ⟨g, eg⟩ : ∃ g : V a → CoreArithmeticNs1920 D.n ℂ, ∀ u, D.e2 (sumDef_266 N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← complex_analytic_eq_lem_140 ?_ (matrix_linear_mem_lem_616 _ _ _) (matrix_linear_mem_lem_616 _ _ _)]
    · simp only [sumDef_266, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [sumDef_266, L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.matrix_linear_eq_lem_4996 _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.sum_eq_zero_lem_176))) _).smul_left _).smul_right _
  have matrixLinearDef_936 : g 0 = 1 := by rw [← eg, ← artin_galois_ne_zero_lem_586 (D := D)]; simp [sumDef_266]
  have artinGaloisDef_260 : ∀ u, MatrixLinearNs34 D (g u) := fun u => eg u ▸ (H.artinGaloisDef_260 D).1 _ ((pow_three' _).trans (matrix_linear_mem_lem_616 _ _ _))
  have logSuppCoeffDef : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, PolynomialRingsRingNs 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (PolynomialRingsRingNs.const _).mul (PolynomialRingsRingNs.mul (by simp only [← eg]; exact (MatrixLinearNs2564.artin_galois_eq_lem_88 (MatrixLinearNs2564.mvpoly_poly_eq_lem_14 h) _).e2)
      fun i k => matrixLinearDef_806 (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ : ∃ m : V a → CoreArithmeticNs1920 D.n ℂ, (∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a,
      (∀ u, PolynomialRingsRingNs (coreArithmeticDef_1116 z) fun z => g u * m z) ∧ m z * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = m z ∧ IsMultiplicativeSpectrumPoint (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨logSuppCoeffDef _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (finrankDef_12.matrix_linear_eq_lem_6810 i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((finrankDef_12.convex_measure_exists_lem_240 z u).2 j).1, eT, ← one_smul ℂ (mvpoly_poly_eq_lem_10 _), ← subsetLogPrice, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := convex_measure_exists_lem_240.2.1 (show z ∈ IsPolynomialRingsExistsPred124 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.mvpoly_poly_coeff_ne_zero_lem (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 hy])
      rw [ga, add_neg_cancel, matrixLinearDef_936, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using logSuppCoeffDef (MatrixLinearNs1452 _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (finrankDef_12.matrixLinearDef_1292 z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear logSuppCoeffDef fl finrankDef_12 eT G G' S₀ S₁
  have up : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ j, ∀ ζ ∈ MatrixLinearNs1188, update z j ζ ∈ IsPolynomialRingsExistsPred124 (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∃ x, IsMultiplicativeSpectrumPoint (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a,
      MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j)) ∧ ∃ β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ, Set.MapsTo β matrixDetMatrixDef_18 D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) matrixDetMatrixDef_18 ∧
        ∀ ζ ∈ MatrixLinearNs1188, IsMultiplicativeSpectrumPoint (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := abelian_heights_eq_lem_2914 ((insert j S).piecewise 0 z)
    refine analytic_mem_of_diff_exp_lem H (matrix_linear_le_lem_238 _ _ ((one_smul ℂ _).symm.trans (subsetLogPrice j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (log_sum_prod_exists_lem _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((log_sum_prod_exists_lem _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← subsetLogPrice, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := zmodZmodDef m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∃ x, IsMultiplicativeSpectrumPoint (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (log_sum_prod_exists_lem z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have matrix_linear_eq_lem_2184 : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [matrix_linear_eq_lem_2184, Finset.piecewise_univ, matrixLinearDef_936, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), PureShimura.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact complex_analytic_eq_lem_126) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ matrixDetMatrixDef_18 := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ MatrixLinearNs1188 := lt_of_lt_of_le (by norm_num) v
        ⟨(polynomial_rings_eq_lem_3516 ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (core_arithmetic_eq_lem_5852 (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine complex_analytic_eq_lem_154 (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact IsCoreArithmeticEqPred2 polynomial_rings_eq_lem_2166 two_pos (mvpoly_poly_eq_lem_1986.mono_left l) (polynomial_rings_eq_lem_4406.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : mvpoly_poly_eq_lem_10 (∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (N j)) = sumDef_266 N s := funext fun i => by simp [sumDef_266, mvpoly_poly_eq_lem_10, s, Finset.sum_apply]
  have t := fun w v => (hx w v).mvpoly_poly_eq_lem_4 (artinGaloisDef_260 s) (eg s ▸ eZ ▸ log_le_lem H (matrix_linear_le_lem_238 _ _ eZ) (hx w v).1)
  have matrix_linear_eq_lem_12938 := complex_analytic_mem_lem_154 (L.det_mem_lem_16 D (∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have val_eq_lem_462 := h0 z fun j => (u j).2
  rw [(log_sum_prod_exists_lem s us).2.2.eq H (t s us)] at matrix_linear_eq_lem_12938
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (IsPolynomialRingsExistsPred124 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have combinatoricsGraphDef_634 := IsCoreArithmeticEqPred2 polynomial_rings_eq_lem_2166 (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (convex_measure_exists_lem_240.2.1.comp ln) (fun ζ v =>
    (convex_measure_exists_lem_240.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at combinatoricsGraphDef_634
  have r : 4 ≤ R := le_trans (by norm_num) polynomial_rings_eq_lem_2166.matrix_linear_le_lem_2338.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z val_eq_lem_462).1, (norm_integral_eq_of_measurable_lem polynomial_rings_eq_lem_2166.matrix_linear_le_lem_2338.2 (by omega) (log_sum_prod_exists_lem 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z val_eq_lem_462).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (complex_analytic_eq_lem_154 (by positivity) (by positivity) combinatoricsGraphDef_634 matrix_linear_eq_lem_12938)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast abelian_heights_le_lem_14 r)), (t z val_eq_lem_462).to (eg _ ▸ artinGaloisDef_260 _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (log_sum_prod_exists_lem z val_eq_lem_462).2.2
end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs172
