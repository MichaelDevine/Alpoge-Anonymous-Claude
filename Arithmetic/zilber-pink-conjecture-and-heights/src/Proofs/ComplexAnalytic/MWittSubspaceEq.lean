import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.ArtinGalois.MTacStep4
import Proofs.CoreArithmetic.PMatrixEq1374

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.M
open PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.L Matrix Topology Filter MvPolynomial
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)

variable {D : PolynomialRingsNs280} {ArtinGaloisNs2926 : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {M k κ : ℕ} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {ε : ℝ}
theorem witt_subspace_eq_lem_688 (a : D.ArtinGaloisNs1316 M k f) (b : D.ArtinGaloisNs1316 M κ f') : D.ArtinGaloisNs1316 M (k + κ) fun x => f x * f' x :=
  ⟨(CoreArithmeticNs3660 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem mvpoly_poly_weighted_homog_eq_lem_16 (a : D.ArtinGaloisNs1316 M k f) (n : ℕ) : D.ArtinGaloisNs1316 M (k * n) fun x => f x ^ n :=
  ⟨(CoreArithmeticNs3660 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem polynomial_rings_le_lem_340 {ι : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) (i : ι) : D.ArtinGaloisNs1316 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem core_arithmetic_le_lem_6248 (h : k ∣ M) : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem mvpoly_poly_cont_eq_lem_6 {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem complex_analytic_eq_of_mvpoly_poly_lem_40 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem analytic_eq_lem_46 (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.IsNormAbsExistsPred8) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem complex_analytic_exists_lem_8 (complex_analytic_eq_lem_406 : IsPolynomialRingsExistsPred156) {E : MatrixLinearNs718 s D} {y Z} (h : PolynomialRingsNs8 s E 0 y) (l : CoreArithmeticNs1946 s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(complex_analytic_eq_lem_406 D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((complex_analytic_eq_lem_406 D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem matrix_linear_eq_of_matrix_lem_218 {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : CoreArithmeticOneNs s t B ψ Z)
    (σ : ℂ →+* ℂ) : CoreArithmeticOneNs s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := IsCoreArithmeticEqPred1214 a (PowerSeries.map σ)
    rw [Matrix.map_mul, (tac_step_4 (s := s) PowerSeries.C).linear_recurrence_eq_lem_504] at this
    simpa [Function.comp_def] using this
  · rw [← matrix_sum_eq_lem_132]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem matrix_linear_exists_of_poly_lem {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → CombinatoricsGraphNs1064} {a a' : CombinatoricsGraphNs1064}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom core_arithmetic_le_lem r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (core_arithmetic_le_lem.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom core_arithmetic_le_lem r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [artin_galois_eq_lem_2646]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (core_arithmetic_le_lem.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (coeff_eq_lem_492 a)).trans (o.symm.trans (coeff_eq_lem_492 a').symm))))) ?_
  · rw [t, (abs_eq_lem_6 (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (abs_eq_lem_6 (b := 0)).2 (h'.mono fun z ⟨v, c, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, linear_recurrence_eq_lem_500, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [linear_recurrence_eq_lem_486]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (coeff_eq_lem_492 _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem complex_analytic_eq_lem_276 (complex_analytic_eq_lem_406 : IsPolynomialRingsExistsPred156) (polynomial_rings_eq_lem_7060 : IsMvpolyPolyDerivExistsPred) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (m0 : MatrixLinearNs806.MatrixLinearNs14) : IsArtinGaloisEventuallyPred2 := by
  intro D ArtinGaloisNs2926 s K N g x y E σ u M S Z w w' IsCoreArithmeticExistsPred526 M0 LinearRecurrenceNs110 h matrixLinearDef_1608 sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := artin_galois_eq_lem_7156 complex_analytic_eq_lem_406 D ArtinGaloisNs2926 s K N g x y E _ w h l
  obtain ⟨ψ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, t'⟩ := artin_galois_eq_lem_7156 complex_analytic_eq_lem_406 D ArtinGaloisNs2926 s K N g x y E _ w' h l'
  obtain rfl := artin_galois_eq_lem_838 D ArtinGaloisNs2926 s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((matrixLinearDef_1608 r).trans (mvpoly_poly_eq_lem_1986 r).symm))
    (fun c => by simp [a2, polynomial_rings_eq_lem_4406, matrixLinearDef_1608]) (matrix_linear_eq_of_matrix_lem_218 a3 σ) polynomial_rings_eq_lem_3516
  obtain ⟨polynomial_rings_lt_lem_158, ε, e0, b⟩ := complex_analytic_exists_lem_8 complex_analytic_eq_lem_406 (artin_galois_ne_zero_lem_16 h) l
  obtain ⟨h_le_hyp_8910, ε', h_step_hyp_14926, b'⟩ := complex_analytic_exists_lem_8 complex_analytic_eq_lem_406 (artin_galois_ne_zero_lem_16 h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have h_ne_zero_hyp_1868 := Metric.mem_ball_self (x := (0 : ℂ)) h_step_hyp_14926
  have B := (ArtinGaloisNs2926.base M M0 LinearRecurrenceNs110).1
  obtain ⟨k, wt⟩ : ∃ k, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (ArtinGaloisNs2926.θ 3) k := (ArtinGaloisNs2926.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨linear_recurrence_eq_lem_476, full⟩⟩ := B.full
  · exact absurd linear_recurrence_eq_lem_476 (lt_irrefl 0)
  have θ : D.ArtinGaloisNs1316 M k fun x => ArtinGaloisNs2926.θ 3 x g.i := ⟨(polynomial_rings_le_lem_340 wt _).1, fun γ c => (polynomial_rings_le_lem_340 wt _).2 γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 c)⟩
  obtain ⟨A, -, li⟩ := ArtinGaloisNs2926.lin M σ y y u M0 LinearRecurrenceNs110 mk
  have absDef_436 : ∀ x x', ArtinGaloisNs2926.IsMatrixLinearExistsPred124 σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ ArtinGaloisNs2926.θ M x') (map σ Q) = c ^ n * σ (eval (ArtinGaloisNs2926.θ M x) Q)) ∧ (ArtinGaloisNs2926.θ 3 x' g.i ≠ 0 → ArtinGaloisNs2926.θ 3 x g.i ≠ 0) ∧
      ∀ j, MatrixLinearNs2372.F.linear_recurrence_le_lem (ArtinGaloisNs2926.θ 3) g.i x' j = σ (MatrixLinearNs2372.F.linear_recurrence_le_lem (ArtinGaloisNs2926.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (ArtinGaloisNs2926.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (ArtinGaloisNs2926.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact complex_analytic_eq_of_mvpoly_poly_lem_40 o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [MatrixLinearNs2372.F.linear_recurrence_le_lem, e, mul_div_mul_left _ _ n]⟩
  have matrix_linear_eq_lem_6810 := mvpoly_poly_cont_eq_lem_6 (F := fun z => ArtinGaloisNs2926.θ M (w' z)) (fun j => analytic_eq_lem_46 b' (B.artin_galois_prop_lem_1672 j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (MatrixLinearNs806.matrixLinearDef_1564 ArtinGaloisNs2926) σ y y u mk).1
  choose! β hβ using fun x' m => (((ArtinGaloisNs2926.lin M _ _ _ _ M0 LinearRecurrenceNs110 mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : ArtinGaloisNs2926.IsMatrixLinearExistsPred124 σ u M x x')
  have n := (artin_galois_ne_zero_lem_632 h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ ArtinGaloisNs2926.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((analytic_eq_lem_46 b θ.1 0 z0).continuousAt.eventually_ne (polynomial_rings_lt_lem_158 ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, ArtinGaloisNs2926.IsMatrixLinearExistsPred124 σ u M (β (w' z)) (w' z) ∧ ArtinGaloisNs2926.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((analytic_eq_lem_46 b' θ.1 0 h_ne_zero_hyp_1868).continuousAt.eventually_ne (h_le_hyp_8910 ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (absDef_436 _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have polynomialRingsDef_766 : ArtinGaloisNs2926.IsMatrixLinearExistsPred124 σ u M y (w' 0) := ⟨u, h_le_hyp_8910.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (polynomial_rings_eq_lem_776 D M _ _ _ M0 LinearRecurrenceNs110 B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 h_step_hyp_14926) fun z m => ⟨_, ⟨(absDef_436 _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := polynomial_rings_eq_lem_7060 D ArtinGaloisNs2926 k M ((e + 1) * j) _ g.i IsCoreArithmeticExistsPred526 wt M0 LinearRecurrenceNs110
    (mul_comm k _ ▸ mvpoly_poly_weighted_homog_eq_lem_16 ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (artin_galois_ne_zero_lem_16 h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ G, D.ArtinGaloisNs1316 M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * ArtinGaloisNs2926.θ 3 y g.i ^ (m' * e) = eval (ArtinGaloisNs2926.θ M y) Q := fun G a => (full _ _).1 (by
    convert witt_subspace_eq_lem_688 a (mvpoly_poly_weighted_homog_eq_lem_16 θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 _ (mvpoly_poly_weighted_homog_eq_lem_16 θ m')
  have key : ∀ i, ∃ a a' : CombinatoricsGraphNs1064, (∀ z, ev z a = G i (w z) / ArtinGaloisNs2926.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / ArtinGaloisNs2926.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', ArtinGaloisNs2926.IsMatrixLinearExistsPred124 σ u M x x' → ArtinGaloisNs2926.θ 3 x g.i ≠ 0 → eval (A *ᵥ ArtinGaloisNs2926.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ ArtinGaloisNs2926.θ M x') (map σ Q) / eval (A *ᵥ ArtinGaloisNs2926.θ M x') (map σ Q₀) = σ (G i x / ArtinGaloisNs2926.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := absDef_436 x x' a
      rw [d _ _ witt_subspace_eq_lem_336, d _ _ matrix_linear_ne_zero_lem_334, ← core_arithmetic_exists_lem_182 x q, ← core_arithmetic_exists_lem_1208 x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (analytic_eq_lem_46 b (g2 i).1.1 0 z0).fun_div ((analytic_eq_lem_46 b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (polynomial_rings_lt_lem_158 ▸ n :))
    have ha' := (matrix_linear_eq_lem_6810 (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 h_ne_zero_hyp_1868).fun_div
      (matrix_linear_eq_lem_6810 (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 h_ne_zero_hyp_1868) (val _ _ polynomialRingsDef_766 n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, matrix_linear_exists_of_poly_lem (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (artin_galois_eventually_lem_112 (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (artin_galois_eventually_lem_112 (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (absDef_436 _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (absDef_436 _ _ k.1).1 k.2⟩, by subst polynomial_rings_lt_lem_158; exact (val _ _ polynomialRingsDef_766 n).2, by subst polynomial_rings_lt_lem_158; exact r2]
  choose a a' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using key
  have := abs_eq_lem_6.1 ((linear_recurrence_eq_lem_320 true).symm.trans ((congrArg _ (abs_eq_lem_6.2 (hS.mono fun z c => by
    rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_486, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (linear_recurrence_eq_lem_320 false)))
  obtain ⟨c, c0, d⟩ := (absDef_436 _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((matrix_linear_eq_lem_6810 (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected h_ne_zero_hyp_1868 ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, linear_recurrence_eq_lem_500 true, linear_recurrence_eq_lem_500 false, v'] with z e1 e2 matrix_linear_eq_lem_9940 ⟨matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := absDef_436 _ _ matrix_linear_eq_lem_662
  rw [e2, matrix_linear_eq_lem_9940, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ matrix_linear_eq_lem_8308), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ matrix_linear_eq_lem_8308)), map_zero, mul_zero]; rfl

end PureShimura.CoreArithmeticNs1968.M
