import Proofs.MvPolynomial.MvpolySubmoduleLinearMap30
import Proofs.MvPolynomial.MvpolyPolyLinearMapEq
import Proofs.Integration.IntegralMvpolyPolyLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

open aux_sym_5167.aux_sym_6953 Finset
variable {d : ℕ}
theorem aux_sym_6938 (G : MvPolynomial (Fin d) ℂ) : ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ s, ‖eval s G‖ ≤ C * (1 + ‖s‖) ^ e := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, norm_nonneg _, by simp⟩
  | add p q u v =>
    obtain ⟨C, e, c, u⟩ := u
    obtain ⟨C', e', c', v⟩ := v
    refine ⟨C + C', e + e', add_nonneg c c', fun s => ?_⟩
    have : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    rw [_root_.map_add, add_mul]
    exact norm_add_le_of_le ((u s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (by omega)) c))
      ((v s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (by omega)) c'))
  | mul_X p i u =>
    obtain ⟨C, e, c, u⟩ := u
    refine ⟨C, e + 1, c, fun s => ?_⟩
    rw [map_mul, eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (u s) ((norm_le_pi_norm s i).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (by positivity)
theorem aux_lem_11135 {E : Polynomial (MvPolynomial (Fin d) ℂ)} (m : E.Monic) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ s t, auxDef_8561 E s t = 0 → ‖t‖ ≤ C * (1 + ‖s‖) ^ e := by
  choose C e C0 h using fun i => aux_sym_6938 (E.coeff i)
  have S0 := sum_nonneg (s := range E.natDegree) fun i _ => C0 i
  refine ⟨∑ i ∈ range E.natDegree, C i + 1, ∑ i ∈ range E.natDegree, e i, add_nonneg S0 zero_le_one, fun s t z => ?_⟩
  have u : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  have c := NNReal.coe_le_coe.2 (Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval s)).ne_zero z).le
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map, NNReal.coe_add, NNReal.coe_one,
    coe_nnnorm] at c
  have p := mul_nonneg S0 (pow_nonneg (zero_le_one.trans u) (∑ i ∈ range E.natDegree, e i))
  rw [add_mul, one_mul]
  refine c.trans (add_le_add ((Real.le_toNNReal_iff_coe_le p).1 (Finset.sup_le fun i w =>
    (Real.le_toNNReal_iff_coe_le p).2 ?_)) (one_le_pow₀ u))
  rw [coe_nnnorm, Polynomial.coeff_map]
  exact (h i s).trans (mul_le_mul (single_le_sum (fun i _ => C0 i) w)
    (pow_le_pow_right₀ u (single_le_sum (fun _ _ => Nat.zero_le _) w)) (by positivity) S0)
theorem complex_analytic_of_mvpoly_lem_6 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (E : Polynomial (MvPolynomial (Fin d) ℂ))
    {s : V → Fin d → ℂ} {t : V → ℂ} {x : V} (a : AnalyticAt ℂ s x) (b : AnalyticAt ℂ t x) :
    AnalyticAt ℂ (fun x => auxDef_8561 E (s x) (t x)) x := by
  simp only [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact analyticAt_fun_sum _ fun i _ =>
    (AnalyticAt.aeval_mvPolynomial (f := s) (analyticAt_pi_iff.1 a) (E.coeff i)).fun_mul (b.fun_pow i)
def aux_sym_676 (E : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ := (E.map (eval s)).roots.toFinset
theorem aux_sym_9907 [Fintype κ] {𝒢 : AuxNs6719 κ d} (g : 𝒢.aux_decl_163 P h) (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ)
    (hf : ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
      ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ x in 𝓝 y, x ∈ zeroLocus ℂ P → f x = F x) :
    ∃ a, ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      eval x a = f x * ∏ t ∈ (aux_sym_676 𝒢.eqn (𝒢.aux_sym_313 x)).erase (eval x 𝒢.sep), (eval x 𝒢.sep - t) := by
  obtain ⟨g1, -, aux_sym_8244, -, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := g
  obtain ⟨p, hp⟩ : ∃ p : (Fin d → ℂ) → ℂ → κ → ℂ, p = fun s t i => auxDef_8561 (𝒢.aux_sym_1845 i) s t / eval s 𝒢.aux_sym_8326 := ⟨_, rfl⟩
  have p1 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → p (𝒢.aux_sym_313 x) (eval x 𝒢.sep) = x := fun x u v =>
    funext fun i => by rw [hp]; exact div_eq_of_eq_mul v (((aux_sym_421 x u v).2 i).symm.trans (mul_comm _ _))
  have aux_sym_1372 : ∀ s t, t ∈ aux_sym_676 𝒢.eqn s ↔ auxDef_8561 𝒢.eqn s t = 0 := fun s t =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (g1.map _).ne_zero)
  have p2 : ∀ s, eval s 𝒢.aux_sym_8326 ≠ 0 → ∀ t ∈ aux_sym_676 𝒢.eqn s, p s t ∈ zeroLocus ℂ P ∧ 𝒢.aux_sym_313 (p s t) = s ∧
      eval (p s t) h ≠ 0 := fun s u t v => by
    obtain ⟨x, c, rfl, rfl⟩ := aux_sym_9160 s t u ((aux_sym_1372 s t).1 v)
    rw [p1 x c u]
    exact ⟨c, rfl, (aux_sym_421 x c u).1⟩
  have cd : ∀ s, eval s 𝒢.aux_sym_8326 ≠ 0 → (aux_sym_676 𝒢.eqn s).card = 𝒢.eqn.natDegree := fun s u =>
    (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (aux_sym_712 s u))).trans
      ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (g1.natDegree_map _))
  obtain ⟨q, hq⟩ : ∃ q : (Fin (d + 1) → ℂ) → ℂ, ∀ w, q w = ∑ t ∈ aux_sym_676 𝒢.eqn (w ∘ Fin.succ), f (p (w ∘ Fin.succ) t) *
    ∏ t' ∈ (aux_sym_676 𝒢.eqn (w ∘ Fin.succ)).erase t, (w 0 - t') := ⟨_, fun _ => rfl⟩
  have aux_sym_5420 : ∀ w, eval w (rename Fin.succ 𝒢.aux_sym_8326) ≠ 0 → AnalyticAt ℂ q w := fun w u => by
    rw [eval_rename] at u
    have pr : ∀ i, AnalyticAt ℂ (fun w : Fin (d + 1) → ℂ => w i) w := analyticAt_pi_iff.1 analyticAt_id
    have aux_sym_4070 : AnalyticAt ℂ (fun w : Fin (d + 1) → ℂ => w ∘ Fin.succ) w := analyticAt_pi_iff.2 fun i => pr i.succ
    choose r r1 r2 aux_sym_1252 _ using fun t : aux_sym_676 𝒢.eqn (w ∘ Fin.succ) => aux_sym_9078.aux_sym_5475.aux_lem_7285 _ 𝒢.eqn (w ∘ Fin.succ) t ((aux_sym_1372 _ _).1 t.2) (by
      rw [aux_sym_9078.aux_sym_5475.aux_sym_7206, ← Polynomial.derivative_map]
      exact (aux_sym_712 _ u).eval₂_derivative_ne_zero (RingHom.id ℂ) ((aux_sym_1372 _ _).1 t.2))
    choose F aux_sym_5369 aux_sym_4354 using fun t : aux_sym_676 𝒢.eqn (w ∘ Fin.succ) => (hf _ (p2 _ u _ t.2).1 (p2 _ u _ t.2).2.2).2
    have a1 : ∀ t, AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => r t (x ∘ Fin.succ)) w := fun t => (r1 t).fun_comp_of_eq aux_sym_4070 rfl
    have aux_sym_4000 : AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => eval (x ∘ Fin.succ) 𝒢.aux_sym_8326) w :=
      (AnalyticOnNhd.eval_mvPolynomial 𝒢.aux_sym_8326 _ trivial).fun_comp_of_eq aux_sym_4070 rfl
    have a2 : ∀ t, AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => p (x ∘ Fin.succ) (r t (x ∘ Fin.succ))) w := fun t => by
      rw [hp]; exact analyticAt_pi_iff.2 fun i => (complex_analytic_of_mvpoly_lem_6 (𝒢.aux_sym_1845 i) aux_sym_4070 (a1 t)).fun_div aux_sym_4000 u
    have c1 := fun t => (a1 t).continuousAt
    have c2 := fun t => (a2 t).continuousAt
    simp only [ContinuousAt, r2] at c1 c2
    refine (analyticAt_fun_sum univ fun t _ => ((aux_sym_5369 t).fun_comp_of_eq (a2 t) (by rw [r2])).fun_mul
      (analyticAt_fun_prod (univ.erase t) fun t' _ => (pr 0).fun_sub (a1 t'))).congr ?_
    filter_upwards [aux_sym_4000.continuousAt.eventually_ne u, eventually_all.2 fun t => aux_sym_4070.continuousAt.tendsto.eventually (aux_sym_1252 t),
      eventually_all.2 fun t => (c2 t).eventually (aux_sym_4354 t), eventually_all.2 fun t => eventually_all.2 fun t' =>
        eventually_all.2 fun c : t ≠ t' => ((c1 t).sub (c1 t')).eventually_ne (sub_ne_zero.2 (Subtype.coe_ne_coe.2 c))]
      with x aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087
    have inj : Function.Injective fun t => r t (x ∘ Fin.succ) := fun t t' c => by_contra fun n => aux_sym_9087 t t' n (sub_eq_zero.2 c)
    rw [hq, ← eq_of_subset_of_card_le (s := univ.image fun t => r t (x ∘ Fin.succ)) (t := aux_sym_676 𝒢.eqn (x ∘ Fin.succ))
      (image_subset_iff.2 fun t _ => (aux_sym_1372 _ _).2 (aux_sym_6691 t)) (by
        rw [card_image_of_injective _ inj, cd _ aux_sym_8407, card_univ, Fintype.card_coe, cd _ u]), sum_image inj.injOn]
    exact sum_congr rfl fun t _ => by
      rw [← image_erase inj, prod_image inj.injOn, aux_sym_5404 t (p2 _ aux_sym_8407 _ ((aux_sym_1372 _ _).2 (aux_sym_6691 t))).1]
  choose E aux_sym_10280 E2 using aux_sym_1654
  obtain ⟨M, e, M0, hM⟩ := aux_lem_11135 (g1.mul (Polynomial.monic_prod_of_monic univ E fun i _ => aux_sym_10280 i))
  simp only [auxDef_8561, Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_eq_zero,
    prod_eq_zero_iff] at hM
  obtain ⟨R, hR⟩ := aux_lem_2690 (d + 1) (rename Fin.succ 𝒢.aux_sym_8326) q ((e + 1) * (N + 𝒢.eqn.natDegree))
    (𝒢.eqn.natDegree * (|C| * (1 + M) ^ (N + 𝒢.eqn.natDegree)))
    ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective d))).2 aux_sym_8244)
    (fun w u => (aux_sym_5420 w u).continuousAt.continuousWithinAt) (fun w v u => ((aux_sym_5420 w u).fun_comp_of_eq
      (f := fun z : ℂ => w + z • v) (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)).differentiableAt)
    fun w u => by
      rw [eval_rename] at u
      have u1 : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
      have key : ∀ x y : ℝ, x ≤ 1 + ‖w‖ → y ≤ M * (1 + ‖w ∘ Fin.succ‖) ^ e → x + y ≤ (1 + M) * (1 + ‖w‖) ^ (e + 1) :=
        fun x y hx hy => by
          rw [add_mul, one_mul]
          exact add_le_add (hx.trans (le_self_pow₀ u1 e.succ_ne_zero)) (hy.trans (mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
              fun i => norm_le_pi_norm w _) 1) e).trans (pow_le_pow_right₀ u1 e.le_succ)) M0))
      rw [hq]
      refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (|C| * ((1 + M) * (1 + ‖w‖) ^ (e + 1)) ^ N *
        ((1 + M) * (1 + ‖w‖) ^ (e + 1)) ^ 𝒢.eqn.natDegree) fun t c => ?_)).trans_eq (by
          rw [cd _ u, nsmul_eq_mul, mul_assoc, ← pow_add, mul_pow, ← pow_mul, mul_assoc, mul_assoc])
      obtain ⟨c1, c2, aux_sym_10146⟩ := p2 _ u t c
      have aux_sym_10046 := fun i => E2 i _ c1
      rw [c2] at aux_sym_10046
      rw [norm_mul, norm_prod]
      exact mul_le_mul ((hf _ c1 aux_sym_10146).1.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (key _ _ u1
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hM _ _ (.inr ⟨i, mem_univ i, aux_sym_10046 i⟩))) N) (by positivity)
        (abs_nonneg C))) ((prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t' c' => (norm_sub_le _ _).trans (key _ _
          ((norm_le_pi_norm w 0).trans (le_add_of_nonneg_left zero_le_one)) (hM _ _ (.inl ((aux_sym_1372 _ _).1
            (mem_of_mem_erase c')))))).trans ((prod_const _).trans_le (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
              (le_add_of_nonneg_right M0) (one_le_pow₀ u1)) (card_erase_le.trans_eq (cd _ u)))))
        (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  refine ⟨aeval (Matrix.vecCons 𝒢.sep 𝒢.coord) R, fun x u v => ?_⟩
  have e : (fun i => eval x (Matrix.vecCons 𝒢.sep 𝒢.coord i)) ∘ Fin.succ = 𝒢.aux_sym_313 x :=
    funext fun i => congrArg (eval x) (Matrix.cons_val_succ _ _ _)
  have m := (aux_sym_1372 _ _).2 (aux_sym_4651 x u)
  refine (comp_aeval_apply _ (aeval x) R).trans ((hR (fun i => eval x (Matrix.vecCons 𝒢.sep 𝒢.coord i))
    (by rwa [eval_rename, e])).symm.trans ?_)
  rw [hq, e, Matrix.cons_val_zero, sum_eq_single_of_mem _ m fun t _ n => mul_eq_zero_of_right _
    (prod_eq_zero (mem_erase.2 ⟨n.symm, m⟩) (sub_self _)), p1 x u v]
theorem aux_lem_27601 : mvpolyIdealComplexDef_39 := fun κ _ P h f N C hP h0 hf => by
  obtain ⟨d, 𝒢, g⟩ := aux_lem_10541 κ P hP h h0
  obtain ⟨a, ha⟩ := aux_sym_9907 g f N C hf
  obtain ⟨b, hb⟩ := aux_sym_9907 g (fun _ => 1) 0 1 fun y _ _ => ⟨by simp, _, analyticAt_const, .of_forall fun _ _ => rfl⟩
  have e : ∀ x, eval x (aeval 𝒢.coord 𝒢.aux_sym_8326) = eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 := fun x => comp_aeval_apply _ (aeval x) _
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_lem_10087 hP (g.2.2.2.1 _ g.2.2.1)
  refine ⟨aeval 𝒢.coord 𝒢.aux_sym_8326 * a, aeval 𝒢.coord 𝒢.aux_sym_8326 * b, fun w =>
    mul_ne_zero aux_sym_9368 ?_ ((map_mul (eval x) _ b).symm.trans (x1 _ w)), fun y u v => ?_⟩
  · rw [hb x x1 ((e x).symm.trans_ne aux_sym_9368), one_mul]
    exact prod_ne_zero_iff.2 fun t c => sub_ne_zero.2 (ne_of_mem_erase c).symm
  have c := (e y).symm.trans_ne (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne v))
  refine ⟨(g.2.2.2.2.2.2.1 y u c).1, eq_div_of_mul_eq v ?_⟩
  rw [map_mul, map_mul, ha y u c, hb y u c]
  ring

end aux_sym_6671.Z.A
