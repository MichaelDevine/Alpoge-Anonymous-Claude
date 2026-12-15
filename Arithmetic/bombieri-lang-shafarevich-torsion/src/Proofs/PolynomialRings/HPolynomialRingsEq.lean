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
import Proofs.SchemesCurves.PolynomialRingsNs410CoreArithmeticNs466
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.SchemesCurves.SchemesCurvesNs36ComplexAnalyticNs64
import Proofs.ComplexAnalytic.HComplexAnalyticIff
import Proofs.ComplexAnalytic.HMvpolyPolyMem

namespace PolynomialRingsNs922.H

open NumberField ArtinGaloisNs790 SchemesCurvesNs36 Matrix Complex
open CoreArithmeticNs1168.K (V MatrixLinearNs1568 MatrixLinearNs1282 CoreArithmeticNs1748 mvpoly_poly_eq_lem_4 IsConvexMeasureExistsPred2 polynomial_rings_ne_zero_of_matrix_abs_lem sym convex_measure_exists_lem_240 Cone suppCoeffDef ex ComplexAnalyticNs154)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem polynomial_rings_eq_zero_lem_76 (s : MatrixLinearNs1282 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : ComplexAnalyticNs154 Ω (2 * k : ℕ) F) (h₃ : ∀ l, mvpoly_poly_eq_lem_4 (2 * k : ℕ) (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F)
    (h₄ : ∀ a, CoreArithmeticNs28 m a → F a = 0) : F = 0 :=
  complex_analytic_eq_zero_lem_62 s h₀ h₁ h₂ h₃ h₄

theorem polynomial_rings_eq_lem_190 (s : MatrixLinearNs1282 Ω) : Cone Set.univ (CoreArithmeticNs1168.K.abelianHeightsDef_556 2 Ω) ∧
    PolynomialRingsNs410.CoreArithmeticNs466 Set.univ (fun _ : Unit => CoreArithmeticNs1168.K.abelianHeightsDef_556 2 Ω) ∧ FewOptimal Set.univ (CoreArithmeticNs1168.K.abelianHeightsDef_556 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, analytic_eq_lem_54 s, fun u _ => complex_analytic_ne_zero_lem_24 s u, (compact_exists_lem s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (complex_analytic_iff_lem_66 s).2 m.2⟩⟩,
    fun u _ t c => s.complex_analytic_eq_zero_of_deriv_lem⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (complex_analytic_iff_lem_66 s).1 (h ())
    filter_upwards [(continuous_sub_right (convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (complex_analytic_iff_lem_66 s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.polynomial_rings_prop_lem_1754
  have f := fun a' => mvpoly_poly_eq_lem_894 s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.abs_le_lem_20 (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => ComplexAnalyticNs154.core_arithmetic_ne_zero_lem_12 s (mvpoly_poly_eq_lem_894 s m).1
    (mvpoly_poly_eq_lem_894 s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := complex_analytic_ne_zero_lem_38 s y
  have := MatrixLinearNs1282.matrix_linear_eq_lem_136 m c (suppCoeffDef 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem polynomial_rings_eq_lem_2648 (s : MatrixLinearNs1282 Ω) (s' : MatrixLinearNs1282 Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), suppCoeffDef 2 Ω a = x • suppCoeffDef 2 Ω' a')
    (h₀ : ∃ x : ℂ, suppCoeffDef 2 Ω 0 = x • suppCoeffDef 2 Ω' 0) :
    ∃ T u, PolynomialRingsNs1156 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, suppCoeffDef 2 Ω a = x • suppCoeffDef 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := s'.polynomial_rings_prop_lem_1754
  have v : ∀ a a', (∃ x : ℂ, suppCoeffDef 2 Ω a = x • suppCoeffDef 2 Ω' a') ↔
      ∃ x : ℂ, CoreArithmeticNs1168.K.abelianHeightsDef_556 2 Ω (P a) = x • CoreArithmeticNs1168.K.abelianHeightsDef_556 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := complex_analytic_ne_zero_lem_38 s a
    obtain ⟨c', p', q'⟩ := complex_analytic_ne_zero_lem_38 s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := complex_analytic_eq_lem_438 s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, suppCoeffDef 2 Ω a = x • suppCoeffDef 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero
  have n' := s'.abelian_heights_ne_zero_lem_360 even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l' := fun l => by
    have := s.complex_analytic_eq_lem_546 even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.complex_analytic_exists_lem this
  have IsNormLePred22 : ∀ {W : Matrix ν ν ℂ}, MatrixLinearNs1282 W → ∀ b, Continuous (suppCoeffDef 2 W · b) := fun w b =>
    (w.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 w _).cont_eq_lem_16.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((IsNormLePred22 s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((IsNormLePred22 s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_lem_10454]; ring)
    (fun _ _ _ => by simp only [map_smul, CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_lem_5380, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_lem_9632]; ring)
    (fun _ _ _ => by simp only [map_smul, CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_lem_7888, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) = exp (Real.pi * I * 4 * β a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.complex_analytic_eq_lem_546 even_two a l
    rw [hx, hx a, map_add, e, s'.complex_analytic_eq_lem_546 even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (CoreArithmeticNs1168.K.PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem l') = 0 := fun l l' => by
    have := complex_analytic_eq_of_cont_lem_6 c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l'), CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (T (polynomial_rings_ne_zero_of_matrix_abs_lem l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (CoreArithmeticNs1168.K.norm_eq_zero_lem_8 (N := β.flip b) fun l =>
      LinearMap.congr_fun (CoreArithmeticNs1168.K.norm_eq_zero_lem_8 (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem polynomial_rings_prop_lem_1320 : ∃ Φ, CoreArithmeticNs158 Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → MatrixLinearNs1282 Ω → MatrixLinearNs1282 Ω' →
    (∀ b : MatrixLinearNs1568 ν m, ∃ x : ℂ, suppCoeffDef 2 Ω (IsConvexMeasureExistsPred2 b) = x • suppCoeffDef 2 Ω' (IsConvexMeasureExistsPred2 b)) →
      ∃ T u, PolynomialRingsNs1156 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := power_2
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero
  have k' : ∀ a, CoreArithmeticNs28 m a → ∃ x : ℂ, suppCoeffDef 2 Ω a = x • suppCoeffDef 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := CoreArithmeticNs1168.K.PolynomialRingsNs1402.zmodZmodDef (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show CoreArithmeticNs1168.K.PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem l' := by
      rw [CoreArithmeticNs1168.K.PolynomialRingsNs1402.witt_eq_of_prime_lem_20, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_lt_lem_124,
        CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.complex_analytic_eq_lem_546 even_two, s'.complex_analytic_eq_lem_546 even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.polynomial_rings_prop_lem_1754
  obtain ⟨T, u, r, t⟩ := polynomial_rings_eq_lem_2648 s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : MatrixLinearNs1568 ν 2 × MatrixLinearNs1568 ν 2 =>
      MvPolynomial.C (suppCoeffDef 2 Ω a p.1) * .X p.2 - .C (suppCoeffDef 2 Ω a p.2) * .X p.1) (by simp; omega)
      (polynomial_rings_eq_lem_190 s').1 (fun k r P a b => ((polynomial_rings_eq_lem_190 s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (complex_analytic_iff_lem_50 (x := suppCoeffDef 2 Ω a) (complex_analytic_ne_zero_lem_24 s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := complex_analytic_ne_zero_lem_38 s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (polynomial_rings_eq_zero_lem_76 s m0 d (mvpoly_poly_eq_lem_894 s m).1 (mvpoly_poly_eq_lem_894 s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.complex_analytic_eq_lem_190, smul_smul, MatrixLinearNs1282.matrix_linear_eq_lem_136 m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (suppCoeffDef 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [CoreArithmeticNs1168.K.PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.complex_analytic_exists_lem (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end PolynomialRingsNs922.H
