import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.MatrixLinear.MatrixLinearNs2286MvpolyPolyMvpoly
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.CoreArithmeticNs3214
open MvPolynomial Filter Topology SmoothHypersurfaces MatrixLinearNs2286
namespace MatrixLinearNs1718
variable {n N a e : ℕ} {J : Type} {G : J → MatrixLinearNs2040 N} {γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → MatrixLinearNs2040 N} {p : E n → E N} {y : E n}
def MatrixLinearNs1510 (e : ℕ) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → MatrixLinearNs2040 N) (p : E n → E N) (y : E n) (ω : ℂ) : Prop :=
  ∀ l S, ω * eval (p y) (γ l S) = p y l ^ e * ∏ t, mvpolyPolySumDef_62 p (S t) y
theorem PolynomialRingsStruct354 (h : WittSubspaceNs614 n a 0 e (Ideal.span (Set.range G)) γ) (m : p y ∈ cone_2 G)
    (t : ∀ w, derivSumDef_2 G (p y) w = 0 → ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u) :
    (∃ ω ≠ 0, MatrixLinearNs1510 e γ p y ω) ∧ ∃ l S, eval (p y) (γ l S) ≠ 0 := by
  have z : Ideal.span (Set.range G) ≤ RingHom.ker (eval (p y)) := Ideal.span_le.2 (Set.range_subset_iff.2 m.2)
  obtain ⟨w, c, li, sp, c0, v⟩ := h.2 ℂ (RingHom.id ℂ) (p y) m.1 fun f q => z q
  choose r u hw using fun i => t (w i) (_root_.funext fun j => sp.le (Submodule.subset_span ⟨i, rfl⟩) (G j) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, ∀ S : Fin (n + 1) → Fin N, (Matrix.of fun i j => w i (S j)).det = b * mvpolyPolySumDef_62 p S y :=
    ⟨_, fun S => (congrArg Matrix.det (Matrix.ext fun i j => congrFun ((hw i).trans (row (r i) (u i)).symm) (S j))).trans
      (mul (Matrix.of fun i => Fin.cons (r i) (u i)) S)⟩
  have v' : ∀ l S, eval (p y) (γ l S) = c * p y l ^ e * (b ^ a * ∏ t, mvpolyPolySumDef_62 p (S t) y) := fun l S => (v l S).trans (by
    rw [Finset.prod_congr rfl fun t _ => hb (S t), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  obtain ⟨S, s0⟩ := MatrixLinearNs2286.mvpolyPolyMvpolyDef li
  obtain ⟨l, convexMeasureDef_642⟩ := Function.ne_iff.1 m.1
  rw [hb] at s0
  have mvpoly_poly_eq_lem_1986 := pow_ne_zero a (left_ne_zero_of_mul s0)
  have matrix_linear_eq_lem_4104 := mul_ne_zero c0 mvpoly_poly_eq_lem_1986
  refine ⟨⟨_, inv_ne_zero matrix_linear_eq_lem_4104, fun l S => ?_⟩, l, fun _ => S, (v' l _).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ convexMeasureDef_642))
    (mul_ne_zero mvpoly_poly_eq_lem_1986 (Finset.prod_ne_zero_iff.2 fun _ _ => right_ne_zero_of_mul s0)))⟩
  rw [v', inv_mul_eq_iff_eq_mul₀ matrix_linear_eq_lem_4104]
  ring
theorem pull (h : WittSubspaceNs614 n a 0 e (Ideal.span (Set.range G)) γ) {p' : E n → E N} {τ : E n → E n} {s : E n → ℂ} {ω : ℂ}
    (b : AnalyticAt ℂ p y) (b' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (d : AnalyticAt ℂ s y)
    (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : MatrixLinearNs1510 e γ p' (τ y) ω) :
    MatrixLinearNs1510 e γ p y ((matrix_linear_eq_lem_128 (fderiv ℝ τ y)).det ^ a * ω) := fun l S => by
  have k₀ : ∀ i, (matrix_linear_eq_lem_128 (fderiv ℝ τ y)).det * mvpolyPolySumDef_62 p' (S i) (τ y) = s y ^ (n + 1) * mvpolyPolySumDef_62 p (S i) y := fun i =>
    polynomial_rings_prop_of_matrix_det_lem_6 b.differentiableAt b'.differentiableAt t.differentiableAt d.differentiableAt (q.mono fun _ => And.right) (S i)
  have k := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => k₀ i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at k
  have u := v l S
  rw [q.self_of_nhds.2, tensorLiouvilleDef_6 (h.1 _ _), Pi.smul_apply, smul_eq_mul, add_zero] at u
  refine mul_left_cancel₀ (pow_ne_zero (e + a * (n + 1)) q.self_of_nhds.1) ?_
  linear_combination (matrix_linear_eq_lem_128 (fderiv ℝ τ y)).det ^ a * u + (s y * p y l) ^ e * k
end MatrixLinearNs1718
open MatrixLinearNs1718
theorem matrix_linear_eq_lem_658 : TensorLiouvilleStruct18 → IsIdealExistsPred14 := by
  intro o n N d a e J G Z ε γ a0 pj h
  have pt := o.PolynomialRingsNs1846
  choose P hP using fun x : Z.M => (pj.artin_galois_prop_lem_1672 _).1 (Z.artin_galois_prop_lem_1672 x) x (mem_chart_source _ x)
  have k := fun (c : ComplexAnalyticNs64 n Z.M) p x (q : ConvexMeasureNs1122 G ε c p x) => PolynomialRingsStruct354 h q.2.self_of_nhds.2.1 fun w => (q.2.self_of_nhds.2.2.2 w).1
  choose Ω h_lt_hyp_268 h_step_hyp_61992 using fun x => (k _ _ x (hP x)).1
  have key : ∀ (c : ComplexAnalyticNs64 n Z.M) p y, y ∈ c.target → ConvexMeasureNs1122 G ε c p (c.symm y) → MatrixLinearNs1510 e γ p y (detDef_6 a Ω c y) := fun c p y m r => by
    obtain ⟨-, t, s, core_arithmetic_eq_lem_10620, w⟩ := (pt n N d J Z.M G ε c _ p (P (c.symm y)) _).2 ((pt n N d J Z.M G ε c c p p _).1 r).1
      ((pt n N d J Z.M G ε _ c _ p _).1 (hP (c.symm y))).1
    have b := r.2.self_of_nhds.1.1
    rw [c.right_inv m] at t core_arithmetic_eq_lem_10620 w b
    exact MatrixLinearNs1718.pull h (τ := chartAt (E n) (c.symm y) ∘ c.symm) b (hP (c.symm y)).2.self_of_nhds.1.1 t core_arithmetic_eq_lem_10620 w (h_step_hyp_61992 (c.symm y))
  refine ⟨Ω, ⟨a0, fun x => ⟨h_lt_hyp_268 x, _, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, ?_⟩⟩, fun c p x _ q =>
    ⟨(k c p x q).2, key c p (c x) (c.map_source q.1) (by rwa [c.left_inv q.1])⟩⟩
  obtain ⟨l, S, n0⟩ := (k _ _ x (hP x)).2
  have q := hP x
  generalize chartAt (E n) x = c at q n0 ⊢
  generalize P x = p at q n0
  have b := q.2.self_of_nhds.1.1
  have g : AnalyticAt ℂ (fun y => eval (p y) (γ l S)) (c x) := (AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp_of_eq' b rfl
  have f : AnalyticAt ℂ (fun y => p y l ^ e * (∏ t, mvpolyPolySumDef_62 p (S t) y) / eval (p y) (γ l S)) (c x) :=
    (((analyticAt_pi_iff.1 b l).fun_pow e).fun_mul (Finset.analyticAt_fun_prod _ fun t _ => matrix_linear_eq_lem_6810 b (S t))).fun_div g n0
  refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
  filter_upwards [((pt n N d J Z.M G ε c c p p x).1 q).2, g.continuousAt.eventually_ne n0,
    c.open_target.mem_nhds (c.map_source q.1)] with y r n1 m
  rw [div_eq_iff n1]
  exact (key c p y m r l S).symm
end ProjectiveVarieties.CoreArithmeticNs3214
