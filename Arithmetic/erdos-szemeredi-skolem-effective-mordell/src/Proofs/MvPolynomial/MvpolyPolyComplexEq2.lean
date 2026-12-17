import Mathlib

namespace AuxNs2315

open MvPolynomial

private theorem aux_lem_52 {τ : Type} (D : MvPolynomial τ ℂ) (x y : τ → ℂ) :
    ∃ F : Polynomial ℂ, ∀ c, F.eval c = eval (fun i => x i + c * (y i - x i)) D := by
  refine ⟨aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) D, fun c => ?_⟩
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, aeval_X, eval_X, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add]

private theorem complex_eval_eq_zero_of_mvpoly_lem_2 {τ : Type} {D : MvPolynomial τ ℂ} (x : τ → ℂ) {y : τ → ℂ} (hy : eval y D ≠ 0) :
    {c : ℂ | eval (fun i => x i + c * (y i - x i)) D = 0}.Countable := by
  obtain ⟨F, hF⟩ := aux_lem_52 D x y
  have ne : F ≠ 0 := by
    rintro rfl
    exact hy (by simpa using (hF 1).symm)
  simp only [← hF]
  exact (Polynomial.finite_setOfPred_isRoot ne).countable

private theorem aux_lem_28257 {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (u : τ → ℂ) : ∃ F : Polynomial ℂ, F.natDegree ≤ n ∧
      F.coeff n = G.coeff (Finsupp.single none n) ∧ ∀ v, F.eval v = eval (fun o => o.elim v u) G := by
  refine ⟨(optionEquivLeft ℂ τ G).map (eval u), Polynomial.natDegree_map_le.trans ?_, ?_,
    fun v => (optionEquivLeft_elim_eval ℂ τ u v G).symm⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans hG.totalDegree_le
  · have zero : ((optionEquivLeft ℂ τ G).coeff n).IsHomogeneous 0 :=
      IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm (by simpa using hG) n 0 rfl
    rw [Polynomial.coeff_map, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 zero.totalDegree_le), eval_C,
      optionEquivLeft_coeff_coeff]
    exact congrArg G.coeff (by ext (_ | i) <;> simp)

theorem complex_eval_ne_zero_of_mvpoly_lem_7 {τ : Type} (D : MvPolynomial τ ℂ) : IsPreconnected {u : τ → ℂ | eval u D ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have conn := (complex_eval_eq_zero_of_mvpoly_lem_2 x hy).isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  refine ⟨(fun c i => x i + c * (y i - x i)) '' {c : ℂ | eval (fun i => x i + c * (y i - x i)) D = 0}ᶜ, ?_,
    ⟨0, by simpa using hx, by simp⟩, ⟨1, by simpa using hy, by simp⟩,
    conn.isPreconnected.image _ (Continuous.continuousOn (by fun_prop))⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hc

theorem eval_ne_zero_of_mvpoly_complex_lem_6 {τ : Type} {D : MvPolynomial τ ℂ} (h : D ≠ 0) : Dense {u : τ → ℂ | eval u D ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y, eval y D ≠ 0 := by
    by_contra! all
    exact h (MvPolynomial.funext fun y => by rw [all y, map_zero])
  intro x
  have := map_mem_closure (f := fun (c : ℂ) i => x i + c * (y i - x i)) (t := {u | eval u D ≠ 0}) (by fun_prop)
    ((complex_eval_eq_zero_of_mvpoly_lem_2 x hy).dense_compl ℝ 0) fun c hc => hc
  simpa using this

theorem mem_of_mvpoly_complex_lem_18 {τ : Type} [Fintype τ] {Z : Set (Option τ → ℂ)} {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (hn : G.coeff (Finsupp.single none n) ≠ 0) (aux_sym_5944 : ∀ z ∈ Z, eval z G = 0)
    {D : MvPolynomial τ ℂ} (hD : D ≠ 0)
    (h : ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = n ∧ ∀ v ∈ s, (fun o => o.elim v u) ∈ Z)
    {z : Option τ → ℂ} (hz : eval z G = 0) : z ∈ closure Z := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have cont : Continuous fun u : τ → ℂ => eval (fun o => o.elim (z none) u) G :=
    (MvPolynomial.continuous_eval G).comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  have e : (fun o : Option τ => o.elim (z none) fun i => z (some i)) = z := funext fun o => by cases o <;> rfl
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

theorem aux_lem_33091 {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (hn : G.coeff (Finsupp.single none n) ≠ 0) (u : τ → ℂ) : {v | eval (fun o => o.elim v u) G = 0}.Finite := by
  obtain ⟨F, -, top, value⟩ := aux_lem_28257 hG u
  simp only [← value]
  exact Polynomial.finite_setOfPred_isRoot (by rintro rfl; exact hn top.symm)

end AuxNs2315
