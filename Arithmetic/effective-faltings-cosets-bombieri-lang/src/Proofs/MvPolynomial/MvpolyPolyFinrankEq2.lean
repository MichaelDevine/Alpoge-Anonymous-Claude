import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Proofs.MvPolynomial.MvpolyPolyFinrankNeZero6

namespace AuxNs2315

open MvPolynomial

private theorem aux_lem_52 {τ : Type} (D : MvPolynomial τ ℂ) (x y : τ → ℂ) :
    ∃ F : Polynomial ℂ, ∀ c, F.eval c = eval (fun i => x i + c * (y i - x i)) D := by
  refine ⟨aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) D, fun c =>
    ?_⟩
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, aeval_X, eval_X, Polynomial.eval_C,
      Polynomial.eval_X,
      Polynomial.eval_add]

private theorem complex_eval_eq_zero_of_mvpoly_lem_2 {τ : Type} {D : MvPolynomial τ ℂ} (x : τ → ℂ) {y : τ →
    ℂ} (hy : eval y D ≠ 0) :
    {c : ℂ | eval (fun i => x i + c * (y i - x i)) D = 0}.Countable := by
  obtain ⟨F, hF⟩ := aux_lem_52 D x y
  have ne : F ≠ 0 := by
    rintro rfl
    exact hy (by simpa using (hF 1).symm)
  simp only [← hF]
  exact (Polynomial.finite_setOfPred_isRoot ne).countable

private theorem aux_lem_28257 {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (u : τ → ℂ) : ∃ F : Polynomial ℂ, F.natDegree ≤ n ∧
      F.coeff n = G.coeff (Finsupp.single none n) ∧ ∀ v, F.eval v = eval (fun o =>
        o.elim v u) G := by
  refine ⟨(optionEquivLeft ℂ τ G).map (eval u), Polynomial.natDegree_map_le.trans ?_, ?_,
    fun v => (optionEquivLeft_elim_eval ℂ τ u v G).symm⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans hG.totalDegree_le
  · have zero : ((optionEquivLeft ℂ τ G).coeff n).IsHomogeneous 0 :=
      IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm (by simpa using hG) n 0 rfl
    rw [Polynomial.coeff_map, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 zero.totalDegree_le),
      eval_C,
      optionEquivLeft_coeff_coeff]
    exact congrArg G.coeff (by ext (_ | i) <;> simp)

theorem complex_eval_ne_zero_of_mvpoly_lem_7 {τ : Type} (D : MvPolynomial τ ℂ) :
    IsPreconnected {u : τ → ℂ | eval u D ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have conn := (complex_eval_eq_zero_of_mvpoly_lem_2 x hy).isConnected_compl_of_one_lt_rank (by
    simp [Complex.rank_real_complex])
  refine ⟨(fun c i => x i + c * (y i - x i)) '' {c : ℂ | eval (fun i =>
    x i + c * (y i - x i)) D = 0}ᶜ, ?_,
    ⟨0, by simpa using hx, by simp⟩, ⟨1, by simpa using hy, by simp⟩,
    conn.isPreconnected.image _ (Continuous.continuousOn (by fun_prop))⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hc

private theorem eval_ne_zero_of_mvpoly_complex_lem_6 {τ : Type} {D : MvPolynomial τ ℂ} (h : D ≠ 0) :
    Dense {u : τ → ℂ | eval u D ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y, eval y D ≠ 0 := by
    by_contra! all
    exact h (MvPolynomial.funext fun y => by rw [all y, map_zero])
  intro x
  have := map_mem_closure (f := fun (c : ℂ) i => x i + c * (y i - x i)) (t := {u | eval u D ≠ 0})
    (by fun_prop)
    ((complex_eval_eq_zero_of_mvpoly_lem_2 x hy).dense_compl ℝ 0) fun c hc => hc
  simpa using this

theorem mem_of_mvpoly_complex_lem_18 {τ : Type} [Fintype τ] {Z : Set (Option τ →
    ℂ)} {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (hn : G.coeff (Finsupp.single none n) ≠ 0) (aux_sym_5944 : ∀ z ∈ Z, eval z G = 0)
    {D : MvPolynomial τ ℂ} (hD : D ≠ 0)
    (h : ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = n ∧ ∀ v ∈ s, (fun o => o.elim v u) ∈ Z)
    {z : Option τ → ℂ} (hz : eval z G = 0) : z ∈ closure Z := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have cont : Continuous fun u : τ → ℂ => eval (fun o => o.elim (z none) u) G :=
    (MvPolynomial.continuous_eval G).comp (continuous_pi fun o => by
      cases o <;> simp only [Option.elim] <;> fun_prop)
  have e : (fun o : Option τ => o.elim (z none) fun i => z (some i)) = z :=
    funext fun o => by cases o <;> rfl
  obtain ⟨u, ⟨h₁, h₂⟩, hu⟩ := (eval_ne_zero_of_mvpoly_complex_lem_6 hD).inter_open_nonempty
    ({u | dist (fun i => z (some i)) u < ε} ∩
      {u | ‖eval (fun o => o.elim (z none) u) G‖ < ‖G.coeff (Finsupp.single none n)‖ * ε ^ n})
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt cont.norm continuous_const))
    ⟨fun i => z (some i), by simpa using hε, by
      simp only [Set.mem_ofPred_eq, e, hz, norm_zero]
      positivity⟩
  obtain ⟨s, card, hs⟩ := h u hu
  obtain ⟨F, deg, top, value⟩ := aux_lem_28257 hG u
  have ne : F.coeff n ≠ 0 := top ▸ hn
  have roots : F.roots = s.val := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    (fun v aux_sym_6589 => (value v).trans (aux_sym_5944 _ (hs v aux_sym_6589))) (card ▸ deg) (by rintro rfl; exact ne rfl)
  have prod : F.eval (z none) = G.coeff (Finsupp.single none n) * ∏ v ∈ s, (z none - v) := by
    rw [(IsAlgClosed.splits F).eval_eq_prod_roots, roots, Polynomial.leadingCoeff,
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg ne, top]
    rfl
  obtain ⟨v, aux_sym_6589, aux_sym_3679⟩ : ∃ v ∈ s, ‖z none - v‖ < ε := by
    by_contra! aux_sym_3399
    rw [Set.mem_ofPred_eq, ← value, prod, norm_mul, norm_prod] at h₂
    refine h₂.not_ge (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← card, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hε.le) aux_sym_3399
  refine ⟨_, hs v aux_sym_6589, (dist_pi_lt_iff hε).2 ?_⟩
  rintro (_ | i)
  · exact (dist_eq_norm _ _).trans_lt aux_sym_3679
  · exact (dist_pi_lt_iff hε).1 h₁ i

theorem aux_lem_33091 {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n)
    (hn : G.coeff (Finsupp.single none n) ≠ 0) (u : τ → ℂ) :
      {v | eval (fun o => o.elim v u) G = 0}.Finite := by
  obtain ⟨F, -, top, value⟩ := aux_lem_28257 hG u
  simp only [← value]
  exact Polynomial.finite_setOfPred_isRoot (by rintro rfl; exact hn top.symm)

end AuxNs2315

namespace AuxNs2315

open MvPolynomial

private noncomputable def aux_sym_2463 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial κ ℂ :=
  ∑ k, C (l (Pi.single k 1)) * X k

private theorem of_linear_map_complex_lem_19 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ →
    ℂ) →ₗ[ℂ] ℂ) :
    (aux_sym_2463 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k

private theorem eval_eq_lem_110 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ)
    (q : κ → ℂ) :
    eval q (aux_sym_2463 l) = l q := by
  conv_rhs => rw [← Finset.univ_sum_single q, map_sum]
  simp only [aux_sym_2463, map_sum, map_mul, eval_C, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem mem_of_mvpoly_linear_map_lem {κ τ : Type} [Fintype κ] [Fintype τ] {T : Set (κ → ℂ)} {r : ℕ}
    {w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (h : ∀ l : (κ → ℂ) →ₗ[ℂ] ℂ,
      ∃ (G : MvPolynomial (Option τ) ℂ) (n : ℕ), n ≤ r ∧ G.IsHomogeneous n ∧
        G.coeff (Finsupp.single none n) ≠ 0 ∧
        ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q))
    {p : κ → ℂ} (h₀ : p ≠ 0)
    (hp : ∀ G : MvPolynomial κ ℂ, G.IsHomogeneous r → (∀ q ∈ T, eval q G = 0) → eval p G = 0) :
      p ∈ closure T := by
  classical
  by_contra hpT
  have hfin : {q | q ∈ closure T ∧ w q = w p}.Finite := by
    choose G n _ hG hn hz using h
    refine (Set.Finite.pi' fun i => aux_lem_33091 (hG (LinearMap.proj i)) (hn _) (w p)).subset fun q
      hq i => ?_
    exact (hz _ _).2 ⟨q, hq.1, by rw [hq.2]; rfl⟩
  have := hfin.to_subtype
  obtain ⟨l, hl⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun q : {q | q ∈ closure T ∧ w q = w p} => Module.Dual.eval ℂ (κ → ℂ) (p - q)) fun q => by
      have hq : p - q ≠ 0 := sub_ne_zero.2 fun e => hpT (e ▸ q.2.1)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      exact ⟨LinearMap.proj i, hi⟩
  obtain ⟨G, n, hnr, hG, -, hz⟩ := h l
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h₀
  set a : Option τ → MvPolynomial κ ℂ :=
    fun o => aux_sym_2463 (o.elim l fun t => (LinearMap.proj t).comp w)
  have he : ∀ q, eval q (aeval a G) = eval (fun o => o.elim (l q) (w q)) G := fun q => by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change aeval q (aeval a G) = aeval _ G
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext o
    cases o <;> exact eval_eq_lem_110 _ q
  have hhom : (aeval a G * X i ^ (r - n)).IsHomogeneous r := by
    have := (hG.aeval a fun o => of_linear_map_complex_lem_19 _).mul (isHomogeneous_X_pow (R := ℂ) i
      (r - n))
    rwa [one_mul, Nat.add_sub_cancel' hnr] at this
  have aux_sym_6589 := hp _ hhom fun q hq => by
    rw [map_mul, he, (hz _).2 ⟨q, subset_closure hq, rfl⟩, zero_mul]
  rw [map_mul, he, map_pow, eval_X, mul_eq_zero] at aux_sym_6589
  obtain ⟨q, hq, e⟩ := (hz _).1 (aux_sym_6589.resolve_right (pow_ne_zero _ hi))
  refine hl ⟨q, hq, funext fun t => (congrFun e (some t)).symm⟩ ?_
  have e0 : l p = l q := congrFun e none
  simp [e0]

end AuxNs2315

namespace AuxNs2315

open MvPolynomial Filter Topology

variable {τ : Type} [Fintype τ] {Z : Set ((τ → ℂ) × ℂ)} {D : MvPolynomial τ ℂ}
    {P : Polynomial (MvPolynomial τ ℂ)}
  {C : ℝ}

omit [Fintype τ] in
private theorem complex_eventually_eq_of_continuous_lem {u : τ → ℂ} {b : (τ → ℂ) → ℂ} (hb : ContinuousAt b u)
    (h : P.derivative.eval₂ (eval u) (b u) ≠ 0) : ∀ᶠ z : (τ → ℂ) × ℂ in 𝓝 (u, b u),
      P.eval₂ (eval z.1) z.2 = P.eval₂ (eval z.1) (b z.1) → z.2 = b z.1 := by
  let G (z : (τ → ℂ) × ℂ) : ℂ :=
    ∑ k ∈ P.support, eval z.1 (P.coeff k) * ∑ i ∈ Finset.range k, z.2 ^ i * b z.1 ^ (k - 1 - i)
  have hc : ContinuousAt G (u, b u) := by
    have hb' : ContinuousAt (fun z : (τ → ℂ) × ℂ => b z.1) (u, b u) :=
      ContinuousAt.comp (f := Prod.fst) hb continuousAt_fst
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousAt
        (tendsto_finsetSum _ fun i _ => ?_)
    exact (continuousAt_snd.pow i).mul (hb'.pow _)
  have h0 : G (u, b u) ≠ 0 := by
    rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum] at h
    simpa only [G, geom_sum₂_self, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      map_mul,
      map_natCast, Polynomial.eval₂_natCast, mul_assoc] using h
  filter_upwards [hc.eventually_ne h0] with z hz e
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hz)
  rw [← sub_eq_zero, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def,
    ← Finset.sum_sub_distrib] at e
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem complex_deriv_mem_of_finset_lem_2 {u : τ → ℂ} {s : Finset ℂ} {b : ℂ → (τ → ℂ) → ℂ}
    (h : ∀ v ∈ s, DifferentiableAt ℂ (b v) u) (j : ℕ) :
    DifferentiableAt ℂ (fun u => (∏ v ∈ s, (Polynomial.X - Polynomial.C (b v u))).coeff j) u := by
  induction s using Finset.cons_induction generalizing j with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine .sub ?_ (h.1.mul (ih h.2 j))
    cases j with
    | zero => simp
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem poly_norm_le_of_complex_lem_4 {s : Finset ℂ} {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) (j : ℕ) :
    ‖(∏ v ∈ s, (Polynomial.X - Polynomial.C v)).coeff j‖ ≤ (1 + B) ^ s.card := by
  induction s using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hB := (norm_nonneg a).trans h.1
    rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Finset.card_cons,
      pow_succ',
      add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.1 (ih h.2 j) (norm_nonneg _) hB)))
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, norm_zero]
      positivity
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem complex_deriv_eq_of_norm_lem_8 (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {V : (τ → ℂ) → Finset ℂ} (hV : ∀ u, eval u D ≠ 0 → ∀ v, v ∈ V u ↔ (u, v) ∈ Z) {u : τ → ℂ}
    (h : eval u D ≠ 0) : ∃ b : ℂ → (τ → ℂ) → ℂ, (∀ v ∈ V u, DifferentiableAt ℂ (b v) u) ∧
      ∀ᶠ w in 𝓝 u, V w = (V u).image (b · w) ∧ Set.InjOn (b · w) (V u) := by
  choose! b aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun v (aux_sym_6589 : v ∈ V u) => branch (u, v) ((hV u h v).1 aux_sym_6589) h
  refine ⟨b, aux_sym_8407, ?_⟩
  have inj : ∀ᶠ w in 𝓝 u, ∀ v ∈ V u, ∀ v' ∈ V u, b v w = b v' w → v = v' := by
    simp only [eventually_all_finset]
    intro v aux_sym_6589 v' hv'
    rcases eq_or_ne v v' with rfl | aux_sym_8036
    · exact .of_forall fun _ _ => rfl
    · have := ((aux_sym_8407 v aux_sym_6589).continuousAt.sub (aux_sym_8407 v' hv').continuousAt).eventually_ne (y := 0)
        (by simpa only [Pi.sub_apply, aux_sym_6691 v aux_sym_6589, aux_sym_6691 v' hv', sub_ne_zero] using aux_sym_8036)
      exact this.mono fun w hw e => absurd (sub_eq_zero.2 e) hw
  have surj : ∀ᶠ w in 𝓝 u, ∀ y ∈ Metric.closedBall (0 : ℂ) (C * ‖u‖ + 1), (w, y) ∈ Z → ∃ v ∈ V u,
    b v w = y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : (u, y) ∈ Z
    · have aux_sym_6589 := (hV u h y).2 hy
      have := complex_eventually_eq_of_continuous_lem (P := P) (aux_sym_8407 y aux_sym_6589).continuousAt (by
        rw [aux_sym_6691 y aux_sym_6589]; exact simple _ hy h)
      rw [aux_sym_6691 y aux_sym_6589] at this
      filter_upwards [this, (continuousAt_fst (p := (u, y))).eventually (aux_sym_5404 y aux_sym_6589)] with z h1 h2 h3
      exact ⟨y, aux_sym_6589, (h1 ((root _ h3).trans (root _ h2).symm)).symm⟩
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun c =>
        hy (closed _ c h)] with z h1 h2
      exact absurd (subset_closure h2) h1
  have aux_sym_3679 : ∀ᶠ w in 𝓝 u, C * ‖w‖ < C * ‖u‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [inj, surj, aux_sym_3679, (eventually_all_finset _).2 aux_sym_5404,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h] with w h1 h2 h3 h4 h5
  refine ⟨Finset.ext fun y => ?_, fun v aux_sym_6589 v' hv' => h1 v aux_sym_6589 v' hv'⟩
  rw [hV w h5, Finset.mem_image]
  exact ⟨fun hy => h2 y (mem_closedBall_zero_iff.2 ((bound _ hy).trans h3.le)) hy,
    fun ⟨v, aux_sym_6589, e⟩ => e ▸ h4 v aux_sym_6589⟩

theorem mvpoly_poly_ne_zero_of_deriv_lem (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) :
      ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      (∀ᶠ u in 𝓝 u₀, ∀ v, (u, v) ∈ Z → Q.eval₂ (eval u) v = 0) ∧
      ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = Q.natDegree ∧ ∀ v ∈ s, (u, v) ∈ Z := by
  classical
  let V (u : τ → ℂ) : Finset ℂ := (P.map (eval u)).roots.toFinset.filter fun v => (u, v) ∈ Z
  have hV (u) (hu : eval u D ≠ 0) (v) : v ∈ V u ↔ (u, v) ∈ Z := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Polynomial.mem_roots fun e => simple (u, v) h hu ?_).2 ?_), h⟩⟩
    · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e, map_zero, Polynomial.eval_zero]
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact root (u, v) h
  have card (u) : (V u).card ≤ P.natDegree := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  clear_value V
  let R (u : τ → ℂ) : Polynomial ℂ := ∏ v ∈ V u, (Polynomial.X - Polynomial.C v)
  have poly (j : ℕ) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, (R u).coeff j = eval u q := by
    refine mvpoly_complex_eq_of_deriv_lem_3 (D := D) (a := fun u =>
      (R u).coeff j) (C := (1 + |C|) ^ P.natDegree)
      (e := P.natDegree) (fun u hu => ?_)
      (fun u hu => ?_) h₀
    · obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := complex_deriv_eq_of_norm_lem_8 root simple branch closed bound hV hu
      refine (complex_deriv_mem_of_finset_lem_2 aux_sym_8407 j).congr_of_eventuallyEq (aux_sym_6691.mono fun w hw => ?_)
      simp only [R]
      rw [hw.1, Finset.prod_image hw.2]
    · refine (poly_norm_le_of_complex_lem_4 (B := |C| * ‖u‖) (fun v aux_sym_6589 => (bound _ ((hV u hu v).1 aux_sym_6589)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) j).trans ?_
      have h1 : 0 ≤ |C| * ‖u‖ := by positivity
      rw [← mul_pow]
      exact (pow_le_pow_right₀ (by linarith) (card u)).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg C, norm_nonneg u]) _)
  choose q hq using poly
  obtain ⟨b, -, aux_sym_6691⟩ := complex_deriv_eq_of_norm_lem_8 root simple branch closed bound hV h₀
  have hd := Polynomial.degree_sum_fin_lt fun j : Fin (V u₀).card => q j
  have deg := Polynomial.natDegree_eq_of_degree_eq_some
    ((Polynomial.degree_add_eq_left_of_degree_lt
      (hd.trans_eq (Polynomial.degree_X_pow _).symm)).trans
      (Polynomial.degree_X_pow _))
  refine ⟨_, Polynomial.monic_X_pow_add hd, deg.trans_le (card u₀), ?_, fun u hu =>
    ⟨V u, Eq.trans ?_ deg.symm,
    fun v aux_sym_6589 => (hV u hu v).1 aux_sym_6589⟩⟩
  swap
  · refine (complex_eval_ne_zero_of_mvpoly_lem_7 D).constant (f := fun u => (V u).card) (fun w hw =>
      ?_) hu h₀
    obtain ⟨b, -, k⟩ := complex_deriv_eq_of_norm_lem_8 root simple branch closed bound hV hw
    exact ((continuousAt_const (y := (V w).card)).congr (k.mono fun x hx => by
      simp only [hx.1, Finset.card_image_of_injOn hx.2])).continuousWithinAt
  filter_upwards [aux_sym_6691, eventually_all.2 fun j : Fin (V u₀).card => hq j,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀] with u h1 h2 h3 v aux_sym_6589
  have m : (R u).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C v
  have d : (R u).natDegree = (V u₀).card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h1.1, Finset.card_image_of_injOn h1.2]
  have e : (R u).eval v = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hV u h3 v).2 aux_sym_6589) (by simp)
  rw [m.as_sum, d, Finset.sum_range] at e
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum, h2] using e

end AuxNs2315

namespace AuxNs2315

open MvPolynomial Module Filter Topology

theorem mvpoly_linear_map_eq_zero_of_finrank_lem {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      (aux_sym_8036 : T.Nonempty)
    (aux_sym_7565 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), (∀ p ∈ T, ‖p ∘ some‖ ≤ C * ‖u (p ∘ some)‖) ∧
      ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀⟩ := aux_sym_8036
  obtain ⟨φ₀, e₀, h_step_29479, -, mem₀, h_step_9874⟩ := aux_sym_7565 p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ :=
    aux_lem_13187 (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 h_step_9874) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := aux_sym_8354 w hτ h_step_29479 ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  exact ⟨u, C', fun p hp => prop _ ⟨p, hp, rfl⟩, free⟩

theorem mvpoly_poly_ne_zero_of_finrank_lem {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      {C C' : ℝ}
    (aux_sym_7565 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {γ : Type} [Fintype γ] [Nonempty γ] {o : γ → Option κ} (hf : ∀ c, ∃ p ∈ T, p (o c) ≠ 0)
    (closed : ∀ p ∈ closure T, (∀ c, p (o c) ≠ 0) → p ∈ T) (bound : ∀ p ∈ T,
      ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0)
    {u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (prop : ∀ p ∈ T, ‖p ∘ some‖ ≤ C' * ‖u (p ∘ some)‖)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0) :
    ∃ (Q : Polynomial (MvPolynomial τ ℂ)) (D : MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ r ∧
      D ≠ 0 ∧
      (∀ p ∈ T, Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) ∧ ∀ x, eval x D ≠ 0 → ∃ s : Finset ℂ,
        s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, u (p ∘ some) = x ∧ p none = v := by
  classical
  let w := u ∘ₗ LinearMap.funLeft ℂ ℂ some
  have aux_sym_4323 : Continuous w := w.continuous_of_finiteDimensional
  choose Δ R h_step_1397 aux_sym_2682 rR aux_sym_10836 using fun c => aux_ne_zero_lem_793 w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono
      nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep (hf c)
  obtain ⟨D, P, aux_sym_1531, deg, root, simple⟩ :
    ∃ (D : MvPolynomial τ ℂ) (P : Option κ → Polynomial (MvPolynomial τ ℂ)),
      D ≠ 0 ∧ (∀ i, (P i).natDegree ≤ r) ∧ (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧
      ∀ p ∈ closure T, eval (w p) D ≠ 0 → (∀ c, p (o c) ≠ 0) ∧ ∀ i,
        (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
    refine ⟨∏ c, Δ c, R (Classical.arbitrary γ), Finset.prod_ne_zero_iff.2 fun c _ => h_step_1397 c, aux_sym_2682 _,
      rR _,
      fun p hp h => ?_⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at h
    exact ⟨fun c => (aux_sym_10836 c p hp (h c (Finset.mem_univ _))).1,
      (aux_sym_10836 _ p hp (h _ (Finset.mem_univ _))).2⟩
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_1531 (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have h_step_48298 : Continuous Ψ := aux_sym_4323.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, aux_sym_10281, hQ, all⟩ :=
    mvpoly_poly_ne_zero_of_deriv_lem (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, aux_sym_5420, rfl, mem, aux_sym_8220⟩ := aux_sym_7565 p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := aux_sym_8354 w hτ aux_sym_5420 fun v aux_sym_6589 => aux_sym_8220 v (funext fun i =>
        complex_deriv_eq_zero_of_mvpoly_lem_2 w aux_sym_5420 (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) aux_sym_6589)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ aux_sym_5420.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_step_48298
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by
          positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z,
            show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _)
        (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) :=
    fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine ⟨Q, D, mon, aux_sym_10281.trans (deg none), aux_sym_1531, fun p hp => (hG p).symm.trans ?_, fun x hx =>
    (all x hx).imp
    fun s hs => ⟨hs.1, fun v aux_sym_6589 => (hs.2 v aux_sym_6589).imp fun p hp => ⟨hp.1, Prod.ext_iff.1 hp.2⟩⟩⟩
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(aux_sym_4323.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

end AuxNs2315
