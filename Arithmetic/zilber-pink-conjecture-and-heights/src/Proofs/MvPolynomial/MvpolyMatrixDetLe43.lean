import Proofs.MvPolynomial.MvpolyMatrixDet209

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z.AuxNs3024
section
open Finset Filter
theorem norm_sum_le_of_complex_lem_22 {z : ℂ} (h : ‖z‖ ≤ 1) (N : ℕ) : 0 ≤ (∑ k ∈ range (N + 1), ∑ j ∈ range k, z ^ (j + 1)).re + 2 * (N + 1) * ‖z‖ := by
  have r : ∀ k, ∑ j ∈ range (k + 1), z ^ (j + 1) = z * (1 + ∑ j ∈ range k, z ^ (j + 1)) := fun k => by
    rw [sum_range_succ', mul_add, mul_sum, add_comm]
    simp only [← pow_succ', zero_add, pow_one, mul_one]
  obtain l | l := le_total ‖z‖ 2⁻¹
  · have b : ∀ k, ‖∑ j ∈ range k, z ^ (j + 1)‖ ≤ 2 * ‖z‖ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [r, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (norm_nonneg _)
    have := (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_card_nsmul (range (N + 1)) _ _ fun k _ => b k))
    rw [card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith [(abs_le.1 this).1]
  have a : Complex.normSq (1 + ∑ j ∈ range N, z ^ (j + 1)) ≤ 2 * (∑ k ∈ range (N + 1), ∑ j ∈ range k, z ^ (j + 1)).re + (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have : Complex.normSq (∑ j ∈ range (N + 1), z ^ (j + 1)) ≤ Complex.normSq (1 + ∑ j ∈ range N, z ^ (j + 1)) := by
        rw [r, map_mul]
        exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (by rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h)
      rw [sum_range_succ _ (N + 1), Complex.add_re, Complex.normSq_add, map_one, one_mul, Complex.conj_re]
      push_cast
      linarith
  nlinarith [Complex.normSq_nonneg (1 + ∑ j ∈ range N, z ^ (j + 1)), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
theorem aux_sym_3632 (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ) (s : Summable b) (z : b i₀ ≠ 0) (l : ∑' i, ‖b i‖ ≤ S * ‖b i₀‖) :
    ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0 := by_contra fun n => by
  have p := norm_pos_iff.2 z
  obtain ⟨m, m1, aux_sym_1112⟩ := Set.exists_max_image _ (‖b ·‖) (eventually_cofinite.1 (s.norm.tendsto_cofinite_zero.eventually_lt_const p))
    ⟨i₀, lt_irrefl _⟩
  have aux_sym_4537 : ∀ i, ‖b i‖ ≤ ‖b m‖ := fun i => (lt_or_ge ‖b i‖ ‖b i₀‖).elim (fun h => h.le.trans (not_lt.1 m1)) fun h => aux_sym_1112 i h.not_gt
  have q := p.trans_le (aux_sym_4537 i₀)
  have c : ∀ i, ‖b i / b m‖ ≤ 1 := fun i => by rw [norm_div]; exact div_le_one_of_le₀ (aux_sym_4537 i) q.le
  have aux_sym_7584 : HasSum (fun i => ‖b i / b m‖) ((∑' i, ‖b i‖) / ‖b m‖) := by simpa using s.norm.hasSum.div_const ‖b m‖
  have h : ∀ j < 8 * S ^ 2, HasSum (fun i => (b i / b m) ^ (j + 1)) 0 := fun j t => by
    have := (Summable.of_norm_bounded (f := fun i => (b i / b m) ^ (j + 1)) aux_sym_7584.summable fun i => by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (c i) j.succ_ne_zero).hasSum
    rwa [show ∑' i, (b i / b m) ^ (j + 1) = 0 by
      simp only [div_pow, tsum_div_const, not_not.1 fun e => n ⟨j + 1, j.succ_pos, t, e⟩, zero_div]] at this
  have k := le_hasSum ((Complex.hasSum_re (hasSum_sum (s := range (8 * S ^ 2 + 1)) fun k a => hasSum_sum (s := range k) fun j t =>
    h j (by have := mem_range.1 a; have := mem_range.1 t; omega))).add (aux_sym_7584.mul_left (2 * (((8 * S ^ 2 : ℕ) : ℝ) + 1)))) m fun i _ => norm_sum_le_of_complex_lem_22 (c i) _
  have g : (∑ k ∈ range (8 * S ^ 2 + 1), (k : ℝ)) * 2 = (8 * S ^ 2 + 1) * (8 * S ^ 2) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (8 * S ^ 2 + 1))
    rw [Nat.add_sub_cancel] at this
    push_cast at this
    exact this
  have u := (div_le_iff₀ q).2 (l.trans (mul_le_mul_of_nonneg_left (aux_sym_4537 i₀) (Nat.cast_nonneg S)))
  simp only [div_self (norm_pos_iff.1 q), one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, norm_one, mul_zero, Complex.zero_re,
    zero_add, Complex.re_sum, Complex.natCast_re] at k
  generalize ∑ k ∈ range (8 * S ^ 2 + 1), (k : ℝ) = T at g k
  push_cast at k
  have w : (0 : ℝ) < 8 * S ^ 2 + 1 := by positivity
  have := mul_le_mul_of_nonneg_left u w.le
  have : (8 * S ^ 2 + 1 : ℝ) * (2 * S ^ 2 + 1) ≤ (8 * S ^ 2 + 1) * S := by linarith
  nlinarith [le_of_mul_le_mul_left this w, sq_nonneg ((S : ℝ) - 1), sq_nonneg (S : ℝ)]
end
open aux_sym_6671.Z aux_sym_6671.Z.aux_sym_6867 Matrix MvPolynomial Filter Topology Metric
variable {s i ρ : ℕ} {p : aux_sym_8737 s} {f g : aux_sym_8737 s → ℂ} {J : Type}
theorem aux_sym_6198 : AnalyticAt ℂ (aux_sym_8325 s) p := analyticAt_const
theorem aux_sym_43 (hf : AnalyticAt ℂ f p) (l : List (Fin s)) :
    aux_sym_1254 (fun _ a => (2 : ℂ) • Pi.single a 1) l f =ᶠ[𝓝 p] fun w => 2 ^ l.length * aux_sym_1254 (aux_sym_8325 s) l f w := by
  induction l with
  | nil => exact .of_forall fun w => by simp [aux_sym_1254]
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), aux_sym_7311 (aux_sym_5420 aux_sym_6198 hf l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    beta_reduce
    rw [fderiv_const_mul d, map_smul, List.length_cons, pow_succ', mul_assoc]; rfl
theorem aux_sym_1733 (s i : ℕ) : ∃ m ≤ (i + 1) ^ (s + 1), ∀ (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (h : aux_sym_8737 s → ℂ) (f : AuxNs133 s i → aux_sym_8737 s → ℂ) p, AnalyticAt ℂ A p →
    AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
      aux_decl_357 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (AuxNs133 s i) * aux_decl_357 (aux_sym_8325 s) f p := by
  obtain ⟨m, hm⟩ := aux_sym_2774 s i
  rcases s.eq_zero_or_pos with rfl | s0
  · exact ⟨0, Nat.zero_le _, fun A h f p a b c => by rw [hm A h f p a b c, det_isEmpty, one_pow, one_pow]⟩
  refine ⟨m, ?_, hm⟩
  obtain ⟨f, a, n⟩ : ∃ f : AuxNs133 s i → aux_sym_8737 s → ℂ, (∀ μ, AnalyticAt ℂ (f μ) 0) ∧ aux_decl_357 (aux_sym_8325 s) f 0 ≠ 0 :=
    ⟨_, fun μ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) _, aux_lem_6059 (x := id) analyticAt_id rfl fderiv_id⟩
  have e := hm (fun _ a => (2 : ℂ) • Pi.single a 1) (fun _ => 1) f 0 analyticAt_const analyticAt_const a
  have e1 : aux_decl_357 (fun _ a => (2 : ℂ) • Pi.single a 1) f 0 = (∏ ν : AuxNs133 s i, 2 ^ (aux_sym_133 ν).length) * aux_decl_357 (aux_sym_8325 s) f 0 :=
    .trans (congrArg det (Matrix.ext fun ν μ => (aux_sym_43 (a μ) _).self_of_nhds)) (det_mul_column _ _)
  have e2 : (of fun a : Fin s => ((2 : ℂ) • Pi.single a 1 : aux_sym_8737 s)) = (2 : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    ext a b; simp [one_apply, Pi.single_apply, eq_comm]
  simp only [one_mul, one_pow, mul_one, e2, det_smul, det_one, Fintype.card_fin] at e
  have aux_sym_7858 := mul_right_cancel₀ n (e.symm.trans e1)
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul] at aux_sym_7858
  have aux_sym_755 : s * m = ∑ ν : AuxNs133 s i, (aux_sym_133 ν).length := Nat.pow_right_injective le_rfl (show 2 ^ _ = 2 ^ _ by exact_mod_cast aux_sym_7858)
  refine (Nat.le_mul_of_pos_left m s0).trans (aux_sym_755.trans_le ((Finset.sum_le_card_nsmul _ _ (i + 1) fun ν _ =>
    ((aux_eq_lem_2223 (aux_sym_98 ν)).trans_le (aux_le_lem_5312 ν)).trans i.le_succ).trans (Nat.mul_le_mul_right _ ?_)))
  exact (Fintype.card_subtype_le _).trans_eq (by simp)

theorem aux_sym_7081 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (b : AuxNs251 (aux_sym_8325 s) i g p 0) : AuxNs251 (aux_sym_8325 s) i (fun w => f w * g w) p 0 := by
  obtain ⟨x, h⟩ := ((List.finite_length_le (Fin s) i).image fun l => ‖aux_sym_1254 (aux_sym_8325 s) l f p‖).bddAbove
  simpa using of_complex_analytic_lem_5 aux_sym_6198 hf hg (fun l e => h ⟨l, e, rfl⟩) b
def aux_sym_3044 (c : Fin ρ → ℂ) (e : Fin ρ → J → aux_sym_8737 s → ℂ) (j : J) (w : aux_sym_8737 s) : ℂ := ∑ a, c a * e a j w
def aux_sym_10665 (F : J → aux_sym_8737 s → ℂ) (p : aux_sym_8737 s) : Prop := ∀ j, AnalyticAt ℂ (F j) p
def AuxNs292 (e : Fin ρ → J → aux_sym_8737 s → ℂ) (p : aux_sym_8737 s) : Prop := ∀ c, (∀ j, ∀ᶠ w in 𝓝 p, aux_sym_3044 c e j w = 0) → c = 0
def D (j : J) (F : J → aux_sym_8737 s → ℂ) : J ⊕ Fin s → aux_sym_8737 s → ℂ := Sum.elim F fun b => aux_sym_1254 (aux_sym_8325 s) [b] (F j)
def W (j : J) (u F : J → aux_sym_8737 s → ℂ) (k : J ⊕ Fin s) (w : aux_sym_8737 s) : ℂ := u j w * D j F k w + -D j u k w * F j w
variable {j : J} {u F : J → aux_sym_8737 s → ℂ}
theorem of_complex_lem_725 {e : Fin ρ → J → aux_sym_8737 s → ℂ} (h : ∀ a, aux_sym_10665 (e a) p) (c : Fin ρ → ℂ) : aux_sym_10665 (aux_sym_3044 c e) p := fun j =>
  Finset.univ.analyticAt_fun_sum fun a _ => analyticAt_const.fun_mul (h a j)
theorem aux_sym_2868 (h : aux_sym_10665 F p) : aux_sym_10665 (D j F) p := Sum.forall.2 ⟨h, fun b => aux_sym_5420 aux_sym_6198 (h j) _⟩
theorem aux_sym_7915 (hu : aux_sym_10665 u p) (h : aux_sym_10665 F p) : aux_sym_10665 (W j u F) p := fun k => ((hu j).fun_mul (aux_sym_2868 h k)).fun_add ((aux_sym_2868 hu k).fun_neg.fun_mul (h j))
theorem aux_sym_1475 {e : Fin (ρ + 1) → J → aux_sym_8737 s → ℂ} (h : ∀ a, aux_sym_10665 (e a) p) (c : Fin (ρ + 1) → ℂ) (k : J ⊕ Fin s) :
    aux_sym_3044 (Fin.tail c) (fun a => W j (e 0) (e a.succ)) k =ᶠ[𝓝 p] W j (e 0) (aux_sym_3044 c e) k := by
  have : D j (aux_sym_3044 c e) k =ᶠ[𝓝 p] aux_sym_3044 c (fun a => D j (e a)) k := by
    rcases k with k | k
    exacts [.rfl, aux_sym_378 _ c aux_sym_6198 (fun a _ => h a j) _]
  filter_upwards [this] with w t
  simp only [W, t, aux_sym_3044, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Fin.tail, mul_left_comm (c _)]
  ring
theorem aux_sym_7093 (hu : aux_sym_10665 u p) (h : aux_sym_10665 F p) (z : ∀ j, AuxNs251 (aux_sym_8325 s) (i + 1) (F j) p 0) (k : J ⊕ Fin s) : AuxNs251 (aux_sym_8325 s) i (W j u F k) p 0 := fun l e => by
  have y : ∀ j, AuxNs251 (aux_sym_8325 s) i (F j) p 0 := fun j l e => z j l (e.trans i.le_succ)
  have x : AuxNs251 (aux_sym_8325 s) i (D j F k) p 0 := by
    rcases k with k | k
    exacts [y k, (norm_iff_lem_27.1 (z j)).2 k]
  exact (congrArg _ (add aux_sym_6198 ((hu j).fun_mul (aux_sym_2868 h k)) ((aux_sym_2868 hu k).fun_neg.fun_mul (h j)) l)).trans_le
    ((norm_add_le_of_le (aux_sym_7081 (hu j) (aux_sym_2868 h k) x l e) (aux_sym_7081 (aux_sym_2868 hu k).fun_neg (h j) (y j) l e)).trans_eq (add_zero _))
theorem aux_sym_5737 (hu : aux_sym_10665 u p) (h : aux_sym_10665 F p) (n : u j p ≠ 0) (z : F j p = 0) (w : ∀ k, ∀ᶠ x in 𝓝 p, W j u F k x = 0) (k : J) :
    ∀ᶠ x in 𝓝 p, F k x = 0 := by
  have d : ∀ k, D j F k =ᶠ[𝓝 p] fun x => D j u k x / u j x * F j x := fun k => by
    filter_upwards [w k, (hu j).continuousAt.eventually_ne n] with x a b
    rw [div_mul_eq_mul_div, eq_div_iff b]
    unfold W at a
    linear_combination a
  have y : ∀ i, AuxNs251 (aux_sym_8325 s) i (F j) p 0 := fun i => by
    induction i with
    | zero => exact norm_iff_lem_15.2 (norm_eq_zero.2 z).le
    | succ i ih => exact norm_iff_lem_27.2 ⟨(norm_eq_zero.2 z).le, fun b => of_nhds_lem_5 (d (.inr b)) (aux_sym_7081 ((aux_sym_2868 hu _).fun_div (hu j) n) (h j) ih)⟩
  filter_upwards [d (.inl k), flat (h j) fun ν => norm_le_zero_iff.1 (y _ _ le_rfl)] with x a b
  exact a.trans (mul_eq_zero_of_right _ b)
theorem aux_sym_6737 [Finite J] {e : Fin ρ → J → aux_sym_8737 s → ℂ} (h : ∀ a, aux_sym_10665 (e a) p) : ∀ᶠ q in 𝓝 p, ∀ a, aux_sym_10665 (e a) q :=
  eventually_all.2 fun a => eventually_all.2 fun j => (h a j).eventually_analyticAt
theorem aux_lem_5035 [Finite J] {e : Fin ρ → J → aux_sym_8737 s → ℂ} (h : ∀ a, aux_sym_10665 (e a) p) (t : AuxNs292 e p) : ∀ᶠ q in 𝓝 p, AuxNs292 e q := by
  obtain ⟨ε, o, b⟩ := Metric.eventually_nhds_iff_ball.1 (aux_sym_6737 h)
  filter_upwards [ball_mem_nhds p o] with q m c z
  exact t c fun j => mem_of_superset (ball_mem_nhds p o) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x a => of_complex_lem_725 (b x a) c j) (convex_ball p ε).isPreconnected m (z j))
theorem aux_sym_10449 (ρ : ℕ) : ∀ (J : Type) [Finite J] (e : Fin ρ → J → aux_sym_8737 s → ℂ) p, (∀ a, aux_sym_10665 (e a) p) → AuxNs292 e p →
    ∃ᶠ q in 𝓝 p, ∀ c, (∀ j, AuxNs251 (aux_sym_8325 s) ρ (aux_sym_3044 c e j) q 0) → c = 0 := by
  induction ρ with
  | zero => exact fun J _ e p _ _ => .of_forall fun q c _ => Subsingleton.elim _ _
  | succ ρ ih =>
    intro J _ e p h t
    have n : ∃ᶠ q in 𝓝 p, ∃ j, e 0 j q ≠ 0 := fun n => one_ne_zero (congrFun (t (Fin.cons 1 0) fun j => n.mono fun w a => by
      simp [aux_sym_3044, Fin.sum_univ_succ, not_not.1 fun y => a ⟨j, y⟩]) 0)
    refine frequently_frequently_nhds.1 ((n.and_eventually ((aux_sym_6737 h).and (aux_lem_5035 h t))).mono fun q ⟨⟨j, n⟩, h, t⟩ => ?_)
    refine ((ih _ (fun a => W j (e 0) (e a.succ)) q (fun a => aux_sym_7915 (h 0) (h _)) fun c z => ?_).and_eventually
      ((aux_sym_6737 h).and ((h 0 j).continuousAt.eventually_ne n))).mono fun x ⟨y, h, n⟩ c z => ?_
    · refine congrArg Fin.tail (t (Fin.cons (-aux_sym_3044 c (Fin.tail e) j q / e 0 j q) c) (aux_sym_5737 (h 0) (of_complex_lem_725 h _) n ?_ fun k => (aux_sym_1475 h _ k).symm.trans (z k)))
      simp [aux_sym_3044, Fin.sum_univ_succ, Fin.tail, n]
    have k : ∀ a, c (Fin.succ a) = 0 := congrFun (y _ fun k => of_nhds_lem_5 (aux_sym_1475 h c k) (aux_sym_7093 (h 0) (of_complex_lem_725 h c) z k))
    have := norm_le_zero_iff.1 (z j [] (Nat.zero_le _))
    exact funext (Fin.cases (by simpa [aux_sym_1254, aux_sym_3044, Fin.sum_univ_succ, k, n] using this) k)
theorem aux_decl_47 (s N ρ : ℕ) (e : Fin ρ → aux_sym_8737 s → ℂ) (z : aux_sym_8737 s → aux_sym_8737 N) (p : aux_sym_8737 s) (he : ∀ a, AnalyticAt ℂ (e a) p) (hz : AnalyticAt ℂ z p)
    (inj : Function.Injective (fderiv ℂ z p)) (ind : ∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) :
    ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : AuxNs133 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
      aux_decl_357 (aux_sym_8325 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0 := by
  refine ((aux_sym_10449 ρ Unit (fun a _ => e a) p (fun a _ => he a) fun c h => ind c (h ())).and_eventually
    ((aux_sym_6737 (J := Unit) fun a _ => he a).and (hz.eventually_analyticAt.and (hz.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds inj))))).mono fun p ⟨y, he, hz, inj⟩ => ?_
  have li : LinearIndependent ℂ fun a (ν : AuxNs133 s ρ) => aux_sym_1254 (aux_sym_8325 s) (aux_sym_133 ν) (e a) p := Fintype.linearIndependent_iff.2 fun c h =>
    congrFun (y c fun _ l m => by
      have r := List.perm_iff_count.2 (aux_eq_lem_14382 (Finsupp.equivFunOnFinite.symm fun a => l.count a))
      obtain ⟨μ, k⟩ := aux_eq_lem_794 (((aux_eq_lem_2223 _).symm.trans r.length_eq).trans_le m)
      rw [← k] at r
      exact (norm_eq_zero.2 ((aux_decl_290 (of_complex_lem_725 he c ()) r).self_of_nhds.symm.trans ((aux_sym_378 _ c aux_sym_6198 (fun a _ => he a ()) _).self_of_nhds.trans
        ((Finset.sum_apply μ _ _).symm.trans (congrFun h μ))))).le)
  obtain ⟨L, hL⟩ := (fderiv ℂ z p).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨ρ', σ, t, d⟩ := aux_sym_8974 li (aux_lem_6059 (i := ρ) (x := fun w => L.toContinuousLinearMap (z w - z p))
    ((L.toContinuousLinearMap.analyticAt _).comp (hz.sub analyticAt_const)) (by simp) ((L.toContinuousLinearMap.hasFDerivAt.comp p
      (hz.differentiableAt.hasFDerivAt.sub_const _)).fderiv.trans (ContinuousLinearMap.ext (LinearMap.congr_fun hL))))
  refine ⟨ρ', σ, fun b => bind₁ (fun a => (LinearMap.toMatrix' L).toMvPolynomial a - C (L (z p) a)) (monomial (aux_sym_98 (t b)) 1),
    fun y => d (.trans (congrArg det (Matrix.ext fun ν μ => ?_)) y)⟩
  rw [of_apply, of_apply]
  beta_reduce
  rcases σ μ with a | b
  · rfl
  refine congrArg (aux_sym_1254 (aux_sym_8325 s) (aux_sym_133 ν) · p) (funext fun w => .trans (congrArg (fun y => eval y (monomial (aux_sym_98 (t b)) 1))
    (funext fun a => ?_)) (eval₂Hom_bind₁ _ _ _ _).symm)
  refine .trans ?_ (map_sub (eval (z w)) _ _).symm
  rw [eval_C, toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec, map_sub]; rfl
end aux_sym_4729.Z.AuxNs3024
