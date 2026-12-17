import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly142
import Proofs.Matrix.MatrixDetComplexEq40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.M
open aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.L Matrix Topology Filter MvPolynomial
open aux_sym_10665.P (aux_sym_10006)

variable {D : AuxStruct54} {aux_sym_10149 : D.AuxNs171} {s : AuxStruct242} {M k κ : ℕ} {f f' : aux_sym_3583 D.n ℝ → ℂ} {w : ℂ → aux_sym_3583 D.n ℝ} {ε : ℝ}
theorem aux_lem_6664 (a : D.AuxStruct153 M k f) (b : D.AuxStruct153 M κ f') : D.AuxStruct153 M (k + κ) fun x => f x * f' x :=
  ⟨(aux_sym_10006 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem aux_sym_7250 (a : D.AuxStruct153 M k f) (n : ℕ) : D.AuxStruct153 M (k * n) fun x => f x ^ n :=
  ⟨(aux_sym_10006 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem aux_lem_5866 {ι : Type} {θ : aux_sym_3583 D.n ℝ → ι → ℂ} (w : AuxStruct23.aux_sym_7418 D M θ k) (i : ι) : D.AuxStruct153 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem aux_sym_10111 (h : k ∣ M) : D.aux_sym_5807 M ≤ D.aux_sym_5807 k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem aux_sym_4205 {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem eval_eq_of_mvpoly_ring_hom_lem_15 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem complex_dist_of_analytic_lem (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.aux_sym_4913) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem complex_analytic_eq_lem_3 (aux_sym_4597 : complexAnalyticNhdsDef_3) {E : aux_sym_2504 s D} {y Z} (h : AuxNs30 s E 0 y) (l : aux_sym_5109 s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(aux_sym_4597 D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((aux_sym_4597 D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem aux_lem_4806 {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : aux_sym_9970 s t B ψ Z)
    (σ : ℂ →+* ℂ) : aux_sym_9970 s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := aux_decl_667 a (PowerSeries.map σ)
    rw [Matrix.map_mul, (aux_sym_1573 (s := s) PowerSeries.C).aux_eq_lem_8174] at this
    simpa [Function.comp_def] using this
  · rw [← aux_eq_lem_10227]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem aux_sym_196 {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → aux_sym_10665} {a a' : aux_sym_10665}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom aux_sym_13 r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (aux_sym_13.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom aux_sym_13 r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [power_series_eq_of_complex_lem]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (aux_sym_13.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (power_series_eq_lem_13 a)).trans (o.symm.trans (power_series_eq_lem_13 a').symm))))) ?_
  · rw [t, (aux_lem_167 (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (aux_lem_167 (b := 0)).2 (h'.mono fun z ⟨v, c, aux_sym_5336, aux_sym_5555, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, aux_sym_5555, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [aux_sym_5336]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (power_series_eq_lem_13 _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem aux_lem_9008 (aux_sym_4597 : complexAnalyticNhdsDef_3) (aux_sym_10479 : mvpolyPolyComplexDef_4) (aux_sym_1389 : auxDef_4396) (m0 : aux_sym_2902.aux_sym_67) : ringHomComplexEventuallyDef := by
  intro D aux_sym_10149 s K N g x y E σ u M S Z w w' aux_sym_10991 M0 aux_sym_7414 h aux_sym_10903 sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := aux_sym_7620 aux_sym_4597 D aux_sym_10149 s K N g x y E _ w h l
  obtain ⟨ψ', aux_sym_8407, aux_sym_6691, aux_sym_5404, t'⟩ := aux_sym_7620 aux_sym_4597 D aux_sym_10149 s K N g x y E _ w' h l'
  obtain rfl := aux_sym_1132 D aux_sym_10149 s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((aux_sym_10903 r).trans (aux_sym_8407 r).symm))
    (fun c => by simp [a2, aux_sym_6691, aux_sym_10903]) (aux_lem_4806 a3 σ) aux_sym_5404
  obtain ⟨aux_sym_6643, ε, e0, b⟩ := complex_analytic_eq_lem_3 aux_sym_4597 (aux_lem_900 h) l
  obtain ⟨h_step_31896, ε', h_step_13168, b'⟩ := complex_analytic_eq_lem_3 aux_sym_4597 (aux_lem_900 h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have h_step_49841 := Metric.mem_ball_self (x := (0 : ℂ)) h_step_13168
  have B := (aux_sym_10149.base M M0 aux_sym_7414).1
  obtain ⟨k, wt⟩ : ∃ k, AuxStruct23.aux_sym_7418 D 3 (aux_sym_10149.θ 3) k := (aux_sym_10149.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨aux_sym_5270, full⟩⟩ := B.full
  · exact absurd aux_sym_5270 (lt_irrefl 0)
  have θ : D.AuxStruct153 M k fun x => aux_sym_10149.θ 3 x g.i := ⟨(aux_lem_5866 wt _).1, fun γ c => (aux_lem_5866 wt _).2 γ (aux_sym_10111 aux_sym_7414 c)⟩
  obtain ⟨A, -, li⟩ := aux_sym_10149.lin M σ y y u M0 aux_sym_7414 mk
  have aux_sym_8248 : ∀ x x', aux_sym_10149.aux_sym_2561 σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ aux_sym_10149.θ M x') (map σ Q) = c ^ n * σ (eval (aux_sym_10149.θ M x) Q)) ∧ (aux_sym_10149.θ 3 x' g.i ≠ 0 → aux_sym_10149.θ 3 x g.i ≠ 0) ∧
      ∀ j, aux_sym_9078.F.aux_sym_138 (aux_sym_10149.θ 3) g.i x' j = σ (aux_sym_9078.F.aux_sym_138 (aux_sym_10149.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (aux_sym_10149.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (aux_sym_10149.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact eval_eq_of_mvpoly_ring_hom_lem_15 o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [aux_sym_9078.F.aux_sym_138, e, mul_div_mul_left _ _ n]⟩
  have aux_sym_5420 := aux_sym_4205 (F := fun z => aux_sym_10149.θ M (w' z)) (fun j => complex_dist_of_analytic_lem b' (B.aux_sym_5811 j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (aux_sym_2902.auxDef_13783 aux_sym_10149) σ y y u mk).1
  choose! β hβ using fun x' m => (((aux_sym_10149.lin M _ _ _ _ M0 aux_sym_7414 mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : aux_sym_10149.aux_sym_2561 σ u M x x')
  have n := (aux_ne_zero_lem_879 h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ aux_sym_10149.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((complex_dist_of_analytic_lem b θ.1 0 z0).continuousAt.eventually_ne (aux_sym_6643 ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, aux_sym_10149.aux_sym_2561 σ u M (β (w' z)) (w' z) ∧ aux_sym_10149.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((complex_dist_of_analytic_lem b' θ.1 0 h_step_49841).continuousAt.eventually_ne (h_step_31896 ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (aux_sym_8248 _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have aux_sym_6666 : aux_sym_10149.aux_sym_2561 σ u M y (w' 0) := ⟨u, h_step_31896.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (aux_sym_1389 D M _ _ _ M0 aux_sym_7414 B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 h_step_13168) fun z m => ⟨_, ⟨(aux_sym_8248 _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := aux_sym_10479 D aux_sym_10149 k M ((e + 1) * j) _ g.i aux_sym_10991 wt M0 aux_sym_7414
    (mul_comm k _ ▸ aux_sym_7250 ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (aux_lem_900 h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have aux_sym_5331 : ∀ G, D.AuxStruct153 M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * aux_sym_10149.θ 3 y g.i ^ (m' * e) = eval (aux_sym_10149.θ M y) Q := fun G a => (full _ _).1 (by
    convert aux_lem_6664 a (aux_sym_7250 θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, aux_sym_1323, aux_sym_1492⟩ := aux_sym_5331 _ (aux_sym_7250 θ m')
  have key : ∀ i, ∃ a a' : aux_sym_10665, (∀ z, ev z a = G i (w z) / aux_sym_10149.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / aux_sym_10149.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, aux_sym_4257, aux_sym_9620⟩ := aux_sym_5331 _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', aux_sym_10149.aux_sym_2561 σ u M x x' → aux_sym_10149.θ 3 x g.i ≠ 0 → eval (A *ᵥ aux_sym_10149.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ aux_sym_10149.θ M x') (map σ Q) / eval (A *ᵥ aux_sym_10149.θ M x') (map σ Q₀) = σ (G i x / aux_sym_10149.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := aux_sym_8248 x x' a
      rw [d _ _ aux_sym_1323, d _ _ aux_sym_4257, ← aux_sym_1492 x q, ← aux_sym_9620 x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (complex_dist_of_analytic_lem b (g2 i).1.1 0 z0).fun_div ((complex_dist_of_analytic_lem b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (aux_sym_6643 ▸ n :))
    have ha' := (aux_sym_5420 (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 h_step_49841).fun_div
      (aux_sym_5420 (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 h_step_49841) (val _ _ aux_sym_6666 n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, aux_sym_196 (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (aux_eq_lem_10026 (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (aux_eq_lem_10026 (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (aux_sym_8248 _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (aux_sym_8248 _ _ k.1).1 k.2⟩, by subst aux_sym_6643; exact (val _ _ aux_sym_6666 n).2, by subst aux_sym_6643; exact r2]
  choose a a' aux_sym_5336 aux_sym_5555 aux_sym_3657 using key
  have := aux_lem_167.1 ((aux_sym_3657 true).symm.trans ((congrArg _ (aux_lem_167.2 (hS.mono fun z c => by
    rw [aux_sym_5336, aux_sym_5336, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (aux_sym_3657 false)))
  obtain ⟨c, c0, d⟩ := (aux_sym_8248 _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((aux_sym_5420 (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected h_step_49841 ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, aux_sym_5555 true, aux_sym_5555 false, v'] with z e1 e2 aux_sym_7858 ⟨aux_sym_755, aux_sym_6595⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := aux_sym_8248 _ _ aux_sym_755
  rw [e2, aux_sym_7858, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ aux_sym_6595), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ aux_sym_6595)), map_zero, mul_zero]; rfl

end aux_sym_6671.aux_sym_5162.M
