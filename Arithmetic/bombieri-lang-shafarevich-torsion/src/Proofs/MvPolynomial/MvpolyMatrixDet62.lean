import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero5
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.aux_sym_8701
open MvPolynomial Filter Topology aux_sym_4033
namespace AuxNs5521
variable {n N e : ℕ} {J : Type} {G : J → aux_sym_7951 N} {γ : Fin N → (Fin 1 → Fin (n + 1) → Fin N) → aux_sym_7951 N} {p : E n → E N} {y : E n}
def Val (e : ℕ) (γ : Fin N → (Fin 1 → Fin (n + 1) → Fin N) → aux_sym_7951 N) (p : E n → E N) (y : E n) (ω : ℂ) : Prop := ∀ l S, ω * eval (p y) (γ l fun _ => S) = p y l ^ e * aux_sym_6281 p S y
theorem ex (h : AuxNs3658 n 1 0 e (Ideal.span (Set.range G)) γ) (m : p y ∈ aux_decl_194 G) (t : ∀ w, aux_sym_3888 G (p y) w = 0 → ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u) :
    (∃ ω ≠ 0, Val e γ p y ω) ∧ ∃ l S, eval (p y) (γ l fun _ => S) ≠ 0 := by
  have z : Ideal.span (Set.range G) ≤ RingHom.ker (eval (p y)) := Ideal.span_le.2 (Set.range_subset_iff.2 m.2)
  obtain ⟨w, c, li, sp, c0, v⟩ := h.2 ℂ (RingHom.id ℂ) (p y) m.1 fun f q => z q
  choose a u hw using fun i => t (w i) (_root_.funext fun j => sp.le (Submodule.subset_span ⟨i, rfl⟩) (G j) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, ∀ S : Fin (n + 1) → Fin N, (Matrix.of fun i j => w i (S j)).det = b * aux_sym_6281 p S y :=
    ⟨_, fun S => (congrArg Matrix.det (Matrix.ext fun i j => congrFun ((hw i).trans (row (a i) (u i)).symm) (S j))).trans (mul (Matrix.of fun i => Fin.cons (a i) (u i)) S)⟩
  have v' : ∀ l S, eval (p y) (γ l fun _ => S) = c * p y l ^ e * (b * aux_sym_6281 p S y) := fun l S => (v l fun _ => S).trans (by rw [Fin.prod_univ_one, hb])
  obtain ⟨S, s0⟩ := aux_sym_14 li
  obtain ⟨l, aux_sym_7933⟩ := Function.ne_iff.1 m.1
  rw [hb] at s0
  have aux_sym_3389 := mul_ne_zero c0 (left_ne_zero_of_mul s0)
  refine ⟨⟨_, inv_ne_zero aux_sym_3389, fun l S => ?_⟩, l, S, (v' l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ aux_sym_7933)) s0)⟩
  rw [v', inv_mul_eq_iff_eq_mul₀ aux_sym_3389]
  ring
theorem aux_sym_1796 (h : AuxNs3658 n 1 0 e (Ideal.span (Set.range G)) γ) {p' : E n → E N} {τ : E n → E n} {s : E n → ℂ} {ω : ℂ} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y))
    (t : AnalyticAt ℂ τ y) (d : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : Val e γ p' (τ y) ω) : Val e γ p y (ω * (aux_sym_211 (fderiv ℝ τ y)).det) := fun l S => by
  have k : (aux_sym_211 (fderiv ℝ τ y)).det * _ = _ := aux_sym_7737 a.differentiableAt a'.differentiableAt t.differentiableAt d.differentiableAt (q.mono fun _ => And.right) S
  have u := v l S
  rw [q.self_of_nhds.2, aux_sym_226 (h.1 _ _), Pi.smul_apply, smul_eq_mul, add_zero, one_mul] at u
  refine mul_left_cancel₀ (pow_ne_zero (e + (n + 1)) q.self_of_nhds.1) ?_
  linear_combination (aux_sym_211 (fderiv ℝ τ y)).det * u + (s y * p y l) ^ e * k
end AuxNs5521
open AuxNs5521

theorem aux_lem_13918 : complexAnalyticEventuallyDef_16 → idealComplexDef_2 := by
  intro pt n N d e J G Z ε γ pj h
  choose P hP using fun x : Z.M => (pj.aux_sym_5811 _).1 (Z.aux_sym_5811 x) x (mem_chart_source _ x)
  have k := fun x => ex h (hP x).2.self_of_nhds.2.1 fun w => ((hP x).2.self_of_nhds.2.2.2 w).1
  choose Ω h_step_6805 h_step_54887 using fun x => (k x).1
  refine ⟨Ω, fun x => ⟨_, Z.aux_sym_5811 x, mem_chart_source _ x, ?_⟩, h_step_6805⟩
  obtain ⟨l, S, n0⟩ := (k x).2
  have q := hP x
  generalize chartAt (E n) x = c at q n0 ⊢
  generalize P x = p at q n0
  have a := q.2.self_of_nhds.1.1
  have g : AnalyticAt ℂ (fun y => eval (p y) (γ l fun _ => S)) (c x) := (AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp_of_eq' a rfl
  have f : AnalyticAt ℂ (fun y => p y l ^ e * aux_sym_6281 p S y / eval (p y) (γ l fun _ => S)) (c x) := (((analyticAt_pi_iff.1 a l).fun_pow e).fun_mul (aux_sym_5420 a S)).fun_div g n0
  refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
  filter_upwards [((pt n N d J Z.M G ε c c p p x).1 q).2, g.continuousAt.eventually_ne n0, c.open_target.mem_nhds (c.map_source q.1)] with y r n1 m
  obtain ⟨-, t, s, aux_sym_4711, w⟩ := (pt n N d J Z.M G ε c _ p (P (c.symm y)) _).2 ((pt n N d J Z.M G ε c c p p _).1 r).1 ((pt n N d J Z.M G ε _ c _ p _).1 (hP (c.symm y))).1
  have b := r.2.self_of_nhds.1.1
  rw [c.right_inv m] at t aux_sym_4711 w b
  have rk : detComplexDef_3 Ω c y = Ω (c.symm y) * (aux_sym_211 (toP c y)).det := by first | rfl | exact mul_comm _ _
  rw [rk, div_eq_iff n1]
  exact (AuxNs5521.aux_sym_1796 h (τ := chartAt (E n) (c.symm y) ∘ c.symm) b (hP (c.symm y)).2.self_of_nhds.1.1 t aux_sym_4711 w (h_step_54887 (c.symm y)) l S).symm
end aux_sym_7646.aux_sym_8701
