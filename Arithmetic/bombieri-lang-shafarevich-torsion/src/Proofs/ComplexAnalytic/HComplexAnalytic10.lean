import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.MatrixLinear.HCoreArithmeticNs158
import Proofs.MatrixLinear.KMatrixLinearEqPart4
import Proofs.ComplexAnalytic.KAbsNeZero

namespace PolynomialRingsNs922.H

open Matrix Complex Filter Topology CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem complex_analytic_prop_lem_10 {k k' : ℝ} {F G : V ν → ℂ} (h : ComplexAnalyticNs154 Ω k F) (h' : ComplexAnalyticNs154 Ω k' G) :
    ComplexAnalyticNs154 Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, artin_galois_eq_lem_10166]; ring⟩

theorem complex_analytic_exists_lem_14 (a b : V ν) (F) : mvpoly_poly_eq_lem_4 1 a (mvpoly_poly_eq_lem_4 1 b F) = ex (2 * sym b a) • mvpoly_poly_eq_lem_4 1 b (mvpoly_poly_eq_lem_4 1 a F) := by
  rw [core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, smul_smul, ← artin_galois_eq_lem_10166, matrix_linear_eq_zero_lem_214 a, add_comm a]
  congr 2
  push_cast
  ring

theorem complex_analytic_ne_zero_lem_18 {K : ℕ} (s : MatrixLinearNs1282 Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : ComplexAnalyticNs154 Ω K F)
    (h₃ : ∀ l, mvpoly_poly_eq_lem_4 K (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    MatrixLinearNs1282 ((K : ℂ) • Ω) ∧ ∀ b : MatrixLinearNs1568 ν K, ∃ c : ℂ, P b G = c • mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have linear_recurrence_eq_lem_476 : (K : ℝ) ≠ 0 := NeZero.ne _
  have linear_recurrence_eq_lem_486 : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : MatrixLinearNs1282 ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [mvpoly_poly_eq_lem_4]
    congr 2
    · simp only [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, mul_add, linear_recurrence_eq_lem_476]
  have g : ComplexAnalyticNs154 ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : convex_measure_exists_lem_240 ((K : ℂ) • Ω) y = (K : ℂ) • convex_measure_exists_lem_240 Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [convex_measure_exists_lem_240, matrix_linear_eq_lem_558, smul_mulVec, smul_smul, linear_recurrence_eq_lem_486]
    simp only [hG, f₂, this, inv_smul_smul₀ linear_recurrence_eq_lem_486, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (matrix_linear_eq_lem_6592 s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, sum_mem_lem_1646]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, sum_mem_lem_46, sum_mem_lem_46, complex_analytic_exists_lem_14, p, matrix_linear_eq_lem_4696, ofReal_intCast, sum_prod_mem_lem_78, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sum_mem_lem_1646]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, sum_mem_lem_46, sum_mem_lem_46, complex_analytic_exists_lem_14, p', matrix_linear_eq_lem_4696, ofReal_intCast, sum_prod_mem_lem_78, one_smul]
  conv_lhs at q' => rw [hc, sum_mem_lem_46, complex_analytic_exists_lem_14, s'.complex_analytic_eq_lem_544, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := complex_analytic_eq_lem_458 (r := sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [complex_analytic_eq_lem_60] at hj
  simp only [sym, IsConvexMeasureExistsPred2, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem complex_analytic_exists_lem_124 (s : MatrixLinearNs1282 Ω) (k : ℕ) : ∃ F, ComplexAnalyticNs154 Ω (2 * k : ℕ) F ∧
    (∀ l, mvpoly_poly_eq_lem_4 (2 * k : ℕ) (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.complex_analytic_ne_zero_lem_26
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [torus_fourier_ne_zero_lem]⟩,
      fun l => funext fun a => by simp [mvpoly_poly_eq_lem_4, torus_fourier_ne_zero_lem], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (mvpoly_poly_eq_lem_4 1 u (CoreArithmeticNs1748 Ω) * mvpoly_poly_eq_lem_4 1 (-u) (CoreArithmeticNs1748 Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert complex_analytic_prop_lem_10 a (complex_analytic_prop_lem_10 (s.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 s u) (s.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (complex_analytic_exists_lem_14 (polynomial_rings_ne_zero_of_matrix_abs_lem l) u (CoreArithmeticNs1748 Ω)) y
      have e₂ := congrFun (complex_analytic_exists_lem_14 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (-u) (CoreArithmeticNs1748 Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.complex_analytic_eq_lem_544, sum_mem_lem_46, smul_smul, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_4] at e₁ e₂
      rw [mvpoly_poly_eq_lem_4] at e₃
      have e₄ : ex (2 * sym u (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * ex (2 * sym (-u) (polynomial_rings_ne_zero_of_matrix_abs_lem l)) = 1 := by
        rw [← artin_galois_eq_lem_10166, matrix_linear_eq_lem_13944, ← torus_fourier_ne_zero_lem]
        congr 1
        push_cast
        ring
      rw [mvpoly_poly_eq_lem_4, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) y = ((2 * k : ℕ) : ℝ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) y +
        (((1 : ℝ) : ℂ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) y + (1 : ℝ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) y) by push_cast; ring, artin_galois_eq_lem_10166, artin_galois_eq_lem_10166]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, complex_analytic_eq_lem_502, one_mul, one_mul]
    · simpa [mvpoly_poly_eq_lem_4, c, torus_fourier_ne_zero_lem_4, complex_analytic_eq_lem_968] using hu

theorem complex_analytic_eq_zero_lem_62 (s : MatrixLinearNs1282 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : ComplexAnalyticNs154 Ω (2 * k : ℕ) F) (h₃ : ∀ l, mvpoly_poly_eq_lem_4 (2 * k : ℕ) (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F)
    (h₄ : ∀ a, CoreArithmeticNs28 m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := complex_analytic_exists_lem_124 s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have linear_recurrence_eq_lem_476 : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (MatrixLinearNs1568 ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_zero_of_sum_lem (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, linear_recurrence_eq_lem_476] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (complex_analytic_ne_zero_lem_18 s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : MatrixLinearNs1568 ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → CoreArithmeticNs1748 ((K : ℂ) • Ω) (IsConvexMeasureExistsPred2 b') = 0 :=
    fun b' q' => by
      have := congrFun p (IsConvexMeasureExistsPred2 b' - IsConvexMeasureExistsPred2 b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, mvpoly_poly_eq_lem_4, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, mvpoly_poly_eq_lem_4, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [torus_fourier_ne_zero_lem_4, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (card_eq_zero_of_sum_lem (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (complex_analytic_ne_zero_lem_18 s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, mvpoly_poly_eq_lem_4, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem analytic_eq_lem_54 (s : MatrixLinearNs1282 Ω) : AnalyticOnNhd ℂ (abelianHeightsDef_556 2 Ω) Set.univ :=
  analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem complex_analytic_ne_zero_lem_38 (s : MatrixLinearNs1282 Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ abelianHeightsDef_556 2 Ω (convex_measure_exists_lem_240 Ω a) = c • suppCoeffDef 2 Ω a :=
  ⟨_, inv_ne_zero (torus_fourier_ne_zero_lem_4 _), by rw [s.complex_analytic_eq_lem_190, inv_smul_smul₀ (torus_fourier_ne_zero_lem_4 _)]⟩

theorem complex_analytic_ne_zero_lem_24 (s : MatrixLinearNs1282 Ω) (z) : abelianHeightsDef_556 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := complex_analytic_ne_zero_lem_38 s a
  rw [hP, q]
  exact smul_ne_zero p (s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero a)

theorem complex_analytic_iff_lem_66 (s : MatrixLinearNs1282 Ω) {z w} :
    (∃ c : ℂ, abelianHeightsDef_556 2 Ω z = c • abelianHeightsDef_556 2 Ω w) ↔ ∃ l, z = w + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) := by
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := complex_analytic_ne_zero_lem_38 s a
  obtain ⟨c', p', q'⟩ := complex_analytic_ne_zero_lem_38 s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.complex_analytic_exists_lem (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, matrix_linear_eq_lem_7036],
    fun ⟨l, e⟩ => ?_⟩
  rw [← matrix_linear_eq_lem_7036, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.complex_analytic_eq_lem_546 even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem compact_exists_lem (s : MatrixLinearNs1282 Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) := by
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

theorem mvpoly_poly_eq_lem_894 (s : MatrixLinearNs1282 Ω) {d : ℕ} {Q : MvPolynomial (MatrixLinearNs1568 ν 2) ℂ} (h : Q.IsHomogeneous d) :
    ComplexAnalyticNs154 Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (suppCoeffDef 2 Ω a) Q) ∧ ∀ l,
      mvpoly_poly_eq_lem_4 (2 * (2 * d) : ℕ) (polynomial_rings_ne_zero_of_matrix_abs_lem l) (fun a => MvPolynomial.eval (suppCoeffDef 2 Ω a) Q) =
        fun a => MvPolynomial.eval (suppCoeffDef 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (abelianHeightsDef_556 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (analytic_eq_lem_54 s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.complex_analytic_eq_lem_190, MatrixLinearNs1282.matrix_linear_eq_lem_136 h, p]
    congr 2
    push_cast
    ring
  · rw [mvpoly_poly_eq_lem_4, s.complex_analytic_eq_lem_546 even_two, MatrixLinearNs1282.matrix_linear_eq_lem_136 h, p, ← mul_assoc, ← artin_galois_eq_lem_10166, matrix_linear_eq_zero_lem_214 a]
    convert one_mul _
    rw [← torus_fourier_ne_zero_lem]
    congr 1
    push_cast
    ring

end PolynomialRingsNs922.H
