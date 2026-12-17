import Proofs.MvPolynomial.MvpolyPolyFinrankMem
import Proofs.MvPolynomial.MvpolyMatrixDet5
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.aux_sym_7717
open aux_sym_9078 Matrix Complex MvPolynomial aux_sym_3620.P Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_7103 aux_sym_10000)
variable {g M b : ℕ}

theorem eval_eq_of_mvpoly_complex_lem_5 {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem mvpoly_le_of_complex_norm_lem {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eval_eq_of_mvpoly_complex_lem_5 (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem det_sum_eq_of_complex_lem {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' aux_sym_6687 g : Set (complexDef_360 g × ℂ))
def aux_sym_6666 (M : ℕ) (x : complexDef_360 g × ℂ) : aux_sym_6119 g M ⊕ (Fin g → aux_sym_6119 g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * aux_sym_9136 M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * aux_sym_1573 M e (sym x.1)
def Y (g M : ℕ) (a : aux_sym_6119 g M ⊕ (Fin g → aux_sym_6119 g M)) (x : U g) : ℂ := aux_sym_6666 M x.1 a

theorem aeval_eval_eq_of_mvpoly_lem_22 {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem aux_lem_28557 {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem mvpoly_complex_lem_9 {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, aeval_eval_eq_of_mvpoly_lem_22, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have aux_sym_5420 : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (aux_sym_5420 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(aux_sym_5420 P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem aux_eq_lem_14727 (v Δ : complexDef_360 g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem aux_lem_5282 (Δ : complexDef_360 g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem complex_eval_eq_zero_of_deriv_lem {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (aux_sym_6589 : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (aux_sym_8220 : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := aux_lem_25287 _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := aux_sym_8220 _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem aux_sym_5236 {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ aux_sym_10409 ℂ y 1) (h' : a' ∈ aux_sym_10409 ℂ y 1) :
    a * a' ∈ aux_sym_10409 ℂ y 2 := aux_mem_lem_2176 (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := aux_sym_10409 ℂ y) h h')

variable (aux_sym_7527 : convexComplexExpDef)
include aux_sym_7527
theorem aux_eq_lem_2879 (c : aux_sym_6119 g M) (v : complexDef_360 g) : aux_sym_3296 M c 1 v = aux_sym_9136 M (sym v) c := ((aux_sym_7527 g).2.2.2.2.2.2.2 M c v).2.1
theorem det_eq_lem_11 (e : Fin g → aux_sym_6119 g M) (v : complexDef_360 g) : aux_sym_1573 M e (sym v) = (of fun j a => aux_sym_3296 M (e a) (fun u => u j) v).det := by
  simp only [aux_sym_1573, fun c => ((aux_sym_7527 g).2.2.2.2.2.2.2 M c v).2.2]

theorem complex_analytic_lem_37 {x : complexDef_360 g × ℂ} (hx : x.1 ∈ aux_sym_6687 g) (a) : AnalyticAt ℂ (aux_sym_6666 M · a) x := by
  have h : ∀ (c : aux_sym_6119 g M) F, AuxNs790 F → AnalyticAt ℂ (fun x : complexDef_360 g × ℂ => aux_sym_3296 M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((aux_lem_10128 aux_sym_7527 M c).aux_sym_5420 F hF _ (aux_mem_lem_1557 aux_sym_7527 hx)) analyticAt_fst
  rcases a with c | e
  · simp only [aux_sym_6666, Sum.elim_inl, ← aux_eq_lem_2879 aux_sym_7527]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (complex_lem_246 aux_sym_7527))
  · simp only [aux_sym_6666, Sum.elim_inr, det_eq_lem_11 aux_sym_7527, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (aux_lem_2488 aux_sym_7527 _)))

theorem mvpoly_ring_hom_lem_13 (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (aux_sym_7527 g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := mvpoly_complex_lem_9 (aux_sym_6666 M) ((aux_sym_7527 g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => complex_analytic_lem_37 aux_sym_7527 hx a) x₀
  unfold Y
  exact h2

theorem mvpoly_complex_eq_zero_lem_20 (h : aux_sym_8606 g M b) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) : ∃ j : Option (aux_sym_6959 g) → aux_sym_6119 g M,
    ∀ P : MvPolynomial (Option (aux_sym_6959 g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.aux_sym_4076 _ (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := complex_eval_eq_zero_of_deriv_lem (fun u => aux_sym_9136 M (sym u)) (aux_sym_7527 g).2.2.2.2.1 (fun u hu c => by
    simp only [← aux_eq_lem_2879 aux_sym_7527]
    exact ((aux_lem_10128 aux_sym_7527 M c).aux_sym_5420 1 (complex_lem_246 aux_sym_7527) _ (aux_mem_lem_1557 aux_sym_7527 hu)).differentiableAt) aux_sym_6589 (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [aux_eq_lem_14727] at h2
      have h3 := h.base.aux_sym_8220 _ (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) _ _ (aux_lem_5282 Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [aeval_eval_eq_of_mvpoly_lem_22] at this
  simpa only [Function.comp_apply, Y, aux_sym_6666, Sum.elim_inl, Pi.zero_apply] using this

theorem mvpoly_complex_ne_zero_lem_27 (h : aux_sym_8606 g M b) (j : Option (aux_sym_6959 g) → aux_sym_6119 g M) (a) : ∃ P : MvPolynomial (Option (Option (aux_sym_6959 g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (aux_sym_6959 g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, aux_sym_838⟩ := h.aux_sym_2024 fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      mvpoly_le_of_complex_norm_lem fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [aeval_eval_eq_of_mvpoly_lem_22, eval_map, ← aeval_def]
    convert aux_sym_838 _ (aux_mem_lem_1557 aux_sym_7527 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, aux_sym_838⟩ := h.aux_sym_9384 e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [aeval_eval_eq_of_mvpoly_lem_22]
    convert aux_sym_838 _ (aux_mem_lem_1557 aux_sym_7527 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem det_lem_55 (Z : Fin g → aux_sym_6119 g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => aux_sym_3296 M d (fun u => u j) x.1.1).det) ∈ aux_sym_10409 ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → aux_sym_6119 g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (aux_mem_lem_1405 (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [det_sum_eq_of_complex_lem, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, aux_sym_6666, Sum.elim_inr, det_eq_lem_11 aux_sym_7527,
    mul_left_comm]

variable (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (hM : 0 < M) (hL : aux_sym_5128 g M)
include aux_sym_1193 hM hL
theorem aux_mem_lem_2180 (k c) : (fun x : U g => exp x.1.2 * aux_sym_4578 M k c 1 x.1.1) ∈ aux_sym_10409 ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := aux_sym_1193 g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : aux_sym_6119 g M) _ =>
    Submodule.smul_mem _ (z d) (aux_mem_lem_1405 (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (complex_lem_246 aux_sym_7527) _ (aux_mem_lem_1557 aux_sym_7527 x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, aux_sym_6666,
    Sum.elim_inl, aux_eq_lem_2879 aux_sym_7527, mul_left_comm]

include aux_sym_4847
omit aux_sym_7527 aux_sym_1193 hM in
theorem aux_ne_zero_lem_1060 (x : U g) (i) : aux_sym_4578 M (aux_sym_2758 i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show aux_sym_2758 (none : Option (Fin g)) = 0 from rfl, add_zero] using ((aux_sym_4847 g M hL).2.2 _ x.2).1 i none 0

theorem complex_lem_270 (a) : aux_sym_3604 ℂ (Y g M) 2 fun x => aux_sym_4184 M a x.1.1 := by
  classical
  have hT : ∀ x : U g, aux_sym_8380 M x.1.1 ≠ 0 := fun x => aux_ne_zero_lem_1060 aux_sym_4847 hL x none
  have m0 : (fun x : U g => exp x.1.2 * aux_sym_8380 M x.1.1) ∈ aux_sym_10409 ℂ (Y g M) 1 := aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine aux_sym_3604.mono ⟨_, m0, aux_lem_28557 fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert aux_mem_lem_1405 (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, aux_sym_4184, Y, aux_sym_6666, Sum.elim_inl, aux_eq_lem_2879 aux_sym_7527, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ aux_sym_5944 using fun i => aux_sym_1193 g M (aux_sym_2758 (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => aux_sym_3296 M d (fun u => u j) x.1.1) =
        diagonal (fun i => aux_sym_4578 M (aux_sym_2758 (some i)) 0 1 x.1.1) * aux_sym_5487 M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, aux_sym_5487, mul_div_cancel₀ _ (aux_ne_zero_lem_1060 aux_sym_4847 hL x _), aux_sym_5944 i _ (aux_lem_2488 aux_sym_7527 j) _ (aux_mem_lem_1557 aux_sym_7527 x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, aux_sym_5236 m0 (det_lem_55 aux_sym_7527 Z), aux_lem_28557 fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => aux_ne_zero_lem_1060 aux_sym_4847 hL x _) ((aux_sym_4847 g M hL).2.2 _ x.2).2.1
    convert aux_sym_5236 (aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL (aux_sym_2758 (some i)) 0)
      (det_lem_55 aux_sym_7527 (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : aux_sym_6119 g M → Fin g → ℂ, ∀ d, (fun j => aux_sym_3296 M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : aux_sym_3296 M c (aux_sym_10534 M x.1.1 i) x.1.1 = (w c ᵥ* (aux_sym_5487 M x.1.1)⁻¹) i := by
      rw [← hw, show aux_sym_10534 M x.1.1 i = fun u => ∑ j, (aux_sym_5487 M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [aux_sym_10534, vecMul, dotProduct, mul_comm],
        (aux_lem_10128 aux_sym_7527 M c).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 x.2) _ _ (aux_lem_2488 aux_sym_7527)]
      simp only [vecMul, dotProduct, mul_comm]
    have aux_sym_5336 := key x
    simp only [hw] at aux_sym_5336
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (aux_sym_5487 M x.1.1)⁻¹) l / aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (aux_sym_5487 M x.1.1)⁻¹ (aux_sym_5487 M x.1.1)) j
        rw [nonsing_inv_mul _ (((aux_sym_4847 g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, aux_sym_5336]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (aux_ne_zero_lem_1060 aux_sym_4847 hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := aux_ne_zero_lem_1060 aux_sym_4847 hL x (some i)
    simp only [Pi.mul_apply, aux_sym_4184, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((aux_sym_4847 g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine aux_sym_3604.mono ⟨_, aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL _ _, aux_lem_28557 fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, aux_sym_4184, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem complex_lem_294 (p : aux_sym_6959 g) : aux_sym_3604 ℂ (Y g M) 2 fun x => ex (x.1.1 p + aux_sym_18 M x.1.1 p) := by
  refine ⟨_, aux_sym_5236 (aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL (aux_sym_2758 (some p.1.1)) 0) (aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL (aux_sym_2758 (some p.1.2)) 0),
    mul_mem (aux_lem_28557 fun x => mul_ne_zero (exp_ne_zero _) (aux_ne_zero_lem_1060 aux_sym_4847 hL x _))
      (aux_lem_28557 fun x => mul_ne_zero (exp_ne_zero _) (aux_ne_zero_lem_1060 aux_sym_4847 hL x _)), ?_⟩
  convert aux_sym_5236 (aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL (aux_sym_2758 (some p.1.1) + aux_sym_2758 (some p.1.2)) 0)
    (aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 hM hL 0 0) using 1
  funext x
  have h1 := aux_ne_zero_lem_1060 aux_sym_4847 hL x (some p.1.1)
  have h2 := aux_ne_zero_lem_1060 aux_sym_4847 hL x (some p.1.2)
  simp only [Pi.mul_apply, ((aux_sym_4847 g M hL).2.2 _ x.2).2.2.2 p, P.aux_sym_8380]
  field_simp

omit aux_sym_7527 aux_sym_1193 aux_sym_4847 hM hL in
theorem aux_lem_31457 : auxDef_7434 := by
  rintro aux_sym_7527 aux_sym_1193 aux_sym_4847 g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (aux_sym_6687 g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : aux_sym_5128 g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.aux_sym_7269
  obtain ⟨j, hj⟩ := mvpoly_complex_eq_zero_lem_20 aux_sym_7527 h hv₀
  have q := complex_lem_270 aux_sym_7527 aux_sym_1193 aux_sym_4847 h.aux_sym_233 hL
  have aux_sym_1323 := (aux_sym_3604.aux_decl_80 q p1).aux_decl_448 (aux_sym_3604.aux_decl_80 q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (aux_lem_28557 fun x => by rw [aeval_eval_eq_of_mvpoly_lem_22, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, aeval_eval_eq_of_mvpoly_lem_22, aeval_eval_eq_of_mvpoly_lem_22, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, aux_sym_1252⟩ := aux_ne_zero_lem_520 (aux_sym_6938 (mvpoly_ring_hom_lem_13 aux_sym_7527 ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (mvpoly_complex_ne_zero_lem_27 aux_sym_7527 h j))
    (Fintype.card_option (α := Option (aux_sym_6959 g))) (e := b * (Fintype.card (aux_sym_3759 g M) * 2) + b * (Fintype.card (aux_sym_3759 g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * aux_sym_8380 M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + aux_sym_18 M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact aux_sym_3604.mono (e := 1) ⟨1, aux_mem_lem_2176 zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact aux_mem_lem_2180 aux_sym_7527 aux_sym_1193 h.aux_sym_233 hL 0 0⟩ (by omega)
      · exact aux_sym_1323.mono (by omega)
      · exact (complex_lem_294 aux_sym_7527 aux_sym_1193 aux_sym_4847 h.aux_sym_233 hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (aux_sym_10407 h.aux_sym_7269 ?_)), fun v aux_sym_6589 => ?_⟩
  · have a1 : Fintype.card (aux_sym_6119 g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.aux_sym_1786
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (aux_sym_6959 g)) := fun j =>
      ((Le.aux_decl_256 a2).mul (Le.aux_decl_256 a2)).aux_sym_224 ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (aux_sym_6119 g M) = m at a1
    generalize Fintype.card (aux_sym_6959 g) = n at a3
    repeat' first
      | exact Le.aux_decl_256 a1 | exact Le.aux_decl_256 a2 | exact Le.aux_decl_256 le_rfl | exact a3 _ | (apply Le.aux_lem_283; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : aux_sym_8380 M v ≠ 0 := aux_ne_zero_lem_1060 aux_sym_4847 hL ⟨(v, 0), aux_sym_6589⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (aux_sym_6959 g) => o.elim (f v / f' v) fun p => ex (v p + aux_sym_18 M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun aux_sym_1252 ⟨(v, log (t / aux_sym_8380 M v)), aux_sym_6589⟩
      rw [aeval_eval_eq_of_mvpoly_lem_22] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * aux_sym_8380 M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end aux_sym_3620.aux_sym_7717
