import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.MvPolynomial.MvpolyPolyMatrixEq71

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W W.AuxNs3346 A Filter Topology
open aux_sym_9078 (aux_sym_5591)

theorem complex_sum_iff_lem_2 {e : ℕ} (x : Fin (e + 1) → ℂ) (l : Fin (e + 1) → Fin e → ℂ) :
    aux_sym_197 x l ≠ 0 ↔ ∀ (a : ℂ) (ξ : Fin e → ℂ), (∀ j, x j * a + ∑ i, l j i * ξ i = 0) → a = 0 ∧ ξ = 0 := by
  rw [aux_sym_197, Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h a ξ h0 => by_contra fun hn => h ⟨Fin.cons a ξ, fun e => hn ⟨congrFun e 0, funext fun i => congrFun e i.succ⟩,
    funext fun j => (Fin.sum_univ_succ _).trans (h0 j)⟩, fun h ⟨v, v0, aux_sym_6589⟩ => v0 (funext fun i => ?_)⟩
  have := h (v 0) (Fin.tail v) fun j => (Fin.sum_univ_succ _).symm.trans (congrFun aux_sym_6589 j)
  cases i using Fin.cases
  exacts [this.1, congrFun this.2 _]

variable {D : AuxStruct54} {M w r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : aux_sym_3583 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem aux_sym_1398 (E : AuxNs79 D M w z Δ) (hy : y ∈ D.X) : z y ≠ 0 := by
  obtain ⟨a, h, -⟩ := E.aux_sym_722 y hy
  exact fun e => h (by rw [e, dotProduct_zero])
theorem aux_sym_377 (E : AuxNs79 D M w z Δ) {M' k : ℕ} (M0 : 0 < M') (aux_sym_5270 : 0 < k) (h : ∀ o, D.AuxStruct153 M' (k * wt o) (u · o)) {Δ' : ℕ}
    (hΔ : Δ * M' ^ D.n ^ 2 * k ^ aux_decl_190 D ≤ Δ') : AuxNs6552 D.X wt u (aux_decl_190 D) Δ' := by
  refine fun j n P a b => (E.dim M' _ n _ M0 (fun i => eval_of_mvpoly_complex_lem h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ))
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)
variable (M z) in
def complexCompactNormDef (j : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, ‖f y‖ ≤ ε * ‖z y‖ ^ j
variable (M w z wt u ι) in
structure aux_sym_9860 : Prop where
  aux_sym_4243 : ∀ o, D.AuxStruct153 M (w * wt o) (u · o)
  one : ∀ i, wt (ι i) = 1
  eq : ∀ y i, u y (ι i) = z y i
variable (c : AuxStruct245 D β cd)
include c
theorem AuxStruct245.aux_sym_94 {k : ℕ} (h : ∀ o, D.AuxStruct153 M (k * wt o) (u · o)) : IsDomain (aux_sym_7723 D.X wt u) := by
  exact aux_lem_17630 (fun j j' P P' a b e => c.aux_sym_10829 (eval_of_mvpoly_complex_lem h a).1.1 (eval_of_mvpoly_complex_lem h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    ⟨_, aux_sym_10665.P.aux_sym_4150⟩
theorem AuxStruct245.of_complex_lem_598 {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) : D.aux_sym_8435 (aux_decl_357 D β s) := by
  have : aux_decl_357 D β s = ∑ τ : Equiv.Perm (Fin (aux_decl_190 D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => aux_decl_266 D (β a) (s · (τ i)) : Fin (aux_decl_190 D + 1) → _ → ℂ) i := funext fun y => by
    rw [aux_decl_357, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (aux_decl_241 D).sum_mem fun τ _ => (aux_decl_241 D).mul_mem (intCast_mem _ _) ((aux_decl_241 D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.aux_lem_8414 (h _) _]
theorem AuxStruct245.aux_sym_294 {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) (hy : y ∈ D.X) (h0 : aux_decl_357 D β s y ≠ 0) : AuxNs292 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.aux_sym_10829 (c.of_complex_lem_598 h) (eval_of_mvpoly_complex_lem_15 (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.mvpoly_eval_eq_of_complex_lem_17 h P hx a).symm.trans ((c.aux_eq_lem_3894 e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem AuxStruct245.complex_deriv_eq_lem_13 {κ : Type} [Fintype κ] {s : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) (hy : y ∈ D.X) (ξ : Fin (aux_decl_190 D) → ℂ) (j : κ) :
    fderiv ℂ (fun v => s (aux_sym_283 D β v)) (cd y) ξ j = ∑ i, aux_decl_266 D (β i) (s · j) y * ξ i := by
  rw [show fderiv ℂ (fun v => s (aux_sym_283 D β v)) (cd y) = _ from
    fderiv_pi fun j => (c.aux_sym_5420 (h j) _ (c.inv y hy).1).differentiableAt, ContinuousLinearMap.pi_apply]
  conv_lhs => rw [pi_eq_sum_univ' ξ, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, c.aux_decl_204 (h j) hy, smul_eq_mul, mul_comm]
theorem AuxStruct245.low (E : AuxNs79 D M w z Δ) {K : Set _} (hK : K ⊆ D.X) (aux_sym_5653 : IsCompact K) : ∃ δ > 0, ∀ k ∈ K, δ ≤ ‖z k‖ := by
  exact aux_sym_5653.exists_forall_le' (((continuousOn_pi.2 fun i => c.aux_decl_22 (E.aux_sym_4243 i).1.1).mono hK).norm) fun k hk =>
    norm_pos_iff.2 (aux_sym_1398 E (hK hk))
theorem AuxStruct245.sum_of_complex_lem_10 (E : AuxNs79 D M w z Δ) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ) (lam : ℂ) :
    complexCompactNormDef M z (w * (aux_decl_190 D + 1) + 1) fun y => lam * aux_decl_357 D β (fun x j => ∑ i, A j i * z x i) y ^ w := by
  intro ε ε0
  let C := ∑ J : Fin (aux_decl_190 D + 1) → Fin r, ‖∏ j, A j (J j)‖
  have C0 : 0 < ‖lam‖ * C ^ w + 1 := by positivity
  choose K aux_sym_5336 aux_sym_5555 aux_sym_3657 using fun J => E.aux_sym_8427 β J _ (div_pos ε0 C0) c.bs
  refine ⟨⋃ J, K J, Set.iUnion_subset aux_sym_5336, isCompact_iUnion aux_sym_5555, fun y hy => ?_⟩
  obtain ⟨J₀, -⟩ := E.aux_sym_8220 β c.bs y hy.1
  obtain ⟨J, -, aux_sym_5952⟩ := Finset.exists_max_image Finset.univ (fun J => ‖aux_decl_357 D β (fun x => z x ∘ J) y‖) ⟨J₀, Finset.mem_univ _⟩
  have h1 := aux_sym_3657 J y ⟨hy.1, fun ⟨γ, a, x, b, e⟩ => hy.2 ⟨γ, a, x, Set.mem_iUnion.2 ⟨J, b⟩, e⟩⟩
  have h2 : ‖aux_decl_357 D β (fun x j => ∑ i, A j i * z x i) y‖ ≤ C * ‖aux_decl_357 D β (fun x => z x ∘ J) y‖ := by
    rw [c.sum_prod_of_complex_lem_2 (fun i => (E.aux_sym_4243 i).1.1) A hy.1, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (aux_sym_5952 I hI) (norm_nonneg _)))
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖lam‖ * (C ^ w * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (aux_decl_190 D + 1) + 1))) := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 w).trans (by rw [mul_pow]; gcongr)
    _ ≤ (‖lam‖ * C ^ w + 1) * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (aux_decl_190 D + 1) + 1)) := by
        rw [← mul_assoc]; gcongr; linarith
    _ = _ := by field_simp

omit c in
theorem of_complex_eval_lem_2 (S : aux_sym_9860 M w z wt u ι) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (b : aux_sym_9078.F.AuxNs400 D.X θ 𝒯)
    {k : ℕ} (hk : ∀ j f, D.AuxStruct153 M ((k + 1) * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P)
    {x : σ ⊕ κ → ℂ} (hx : x ∈ aux_sym_1100 D.X (Sum.elim (fun o => w * wt o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) {i : Fin r}
    (h1 : x (.inl (ι i)) ≠ 0) (h2 : x ∘ .inr ≠ 0) (h3 : ∃ T ∈ 𝒯, ∏ i ∈ T, x (.inr i) ≠ 0) : x ∘ .inl ∈ aux_sym_10149 D.X wt u := by
  obtain ⟨τ, hτ, a, -, ha⟩ := b.image (x ∘ .inr) h2 h3 fun j P hP h0 => by
    rw [← eval_rename]
    refine hx _ ?_
    rintro _ ⟨y, hy, l, rfl⟩
    rw [eval_rename]
    exact (AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (mul_eq_zero_of_right _ (h0 y hy))
  have h4 : ∀ o, x (.inl o) * x (.inl (ι i)) ^ (wt o * k) = a ^ (w * wt o) * (u τ o * z τ i ^ (wt o * k)) := fun o => by
    obtain ⟨P, hP, h0⟩ := hk (w * wt o) _ (by
      convert aux_lem_6664 (S.aux_sym_4243 o) (aux_sym_7250 (S.aux_sym_4243 (ι i)) (wt o * k)) using 1
      rw [S.one]; ring)
    have := hx (X (.inl o) * X (.inl (ι i)) ^ (wt o * k) - rename .inr P) (by
      rintro _ ⟨y, hy, l, rfl⟩
      rw [map_sub, eval_rename]
      refine sub_eq_zero.2 (Eq.trans ?_ ((AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (congrArg _ (h0 y hy).symm)).symm)
      simp only [map_mul, map_pow, eval_X, Sum.elim_inl, S.one]
      ring)
    rw [map_sub, eval_rename, ha, show eval (a • θ τ) P = _ * eval _ P from AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hP a (θ τ), ← h0 τ hτ,
      sub_eq_zero, S.eq] at this
    simpa using this
  have h5 := h4 (ι i)
  rw [S.one, S.eq, one_mul, mul_one, ← pow_succ', ← pow_succ'] at h5
  have z0 : z τ i ≠ 0 := fun e => pow_ne_zero _ h1 (by rw [h5, e]; simp)
  refine ⟨τ, hτ, x (.inl (ι i)) / z τ i, funext fun o => mul_right_cancel₀ (pow_ne_zero (wt o * k) h1) ((h4 o).trans ?_)⟩
  rw [pow_mul a, (eq_div_iff (pow_ne_zero _ z0)).2 h5.symm]
  simp only [div_pow]
  field_simp
  ring
omit c in
theorem aux_sym_3519 (E : AuxNs79 D M w z Δ) (S : aux_sym_9860 M w z wt u ι) {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {k : ℕ} (h_step_4978 : ∀ i, D.AuxStruct153 M (k * 1) (θ · i))
    {v : σ → ℂ} (aux_sym_6589 : v ∈ aux_sym_1100 D.X wt u) : ∃ v' ∈ aux_sym_1100 D.X (Sum.elim (fun o => w * wt o) fun _ => k) fun y => Sum.elim (u y) (θ y),
      ∀ o, eval v' (X (.inl o)) = v o := by
  have aux_sym_6643 := E.pos.2.2.2.1
  have := up (Y := D.X) (w := Sum.elim (fun o => w * wt o) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => aux_sym_6589 F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine aux_lem_23215 hT aux_sym_6643 ?_
      rw [← map_pow (aux_sym_3475 D.X _ _)]
      refine aux_lem_29077 (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (ι i)) : MvPolynomial (σ ⊕ κ) ℂ)) (fun i => ?_) ?_ ?_ hT
        fun i => hs (ι i)
      · have := isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inl (ι i))
        rwa [Sum.elim_inl, S.one, mul_one] at this
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := aux_sym_7250 (h_step_4978 i) w
        rw [mul_one] at this
        simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, S.eq]
        exact E.int M k _ E.pos.2.1 this
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l aux_sym_6643
    have := aux_iff_lem_883.1 hF _ ⟨y, hy, l, rfl⟩
    rw [aeval_eq_lem_122] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this
theorem AuxStruct245.aux_sym_4418 [Fintype σ] (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (E : AuxNs79 D M w z Δ) (S : aux_sym_9860 M w z wt u ι) :
    aux_sym_1100 D.X wt u ⊆ closure (aux_sym_10149 D.X wt u) := by
  classical
  intro v aux_sym_6589
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M E.pos.2.1 E.pos.2.2.1
  obtain ⟨k, aux_sym_5270, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  have aux_sym_6643 := E.pos.2.2.2.1
  have h_step_4978 : ∀ i, D.AuxStruct153 M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun o => w * wt o) fun _ => k + 1 with hw'
  set u' : aux_sym_3583 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.aux_sym_94 (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.aux_sym_4243 _
    · rw [mul_comm]; exact h_step_4978 _
  obtain ⟨v', v1, v2⟩ := aux_sym_3519 E S h_step_4978 aux_sym_6589
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_1398 E aux_sym_10665.P.aux_sym_4150)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨T, t1, t2⟩ := b.model.aux_sym_4076 _ aux_sym_10665.P.aux_sym_4150
  have h1 := aux_sym_9054 _ _ (RingHom.ker_isPrime (aux_sym_3475 D.X w' u')) (X (.inl (ι i)) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := aux_iff_lem_883.1 h _ ⟨_, aux_sym_10665.P.aux_sym_4150, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr, S.eq] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (aux_iff_lem_883.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact of_complex_eval_lem_2 S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (aux_iff_lem_883.2 hP)) (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩
theorem AuxStruct245.aux_sym_8914 [Fintype σ] (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (E : AuxNs79 D M w z Δ) (S : aux_sym_9860 M w z wt u ι) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) (h : complexCompactNormDef M z j fun y => eval (u y) P) {v : σ → ℂ} (aux_sym_6589 : v ∈ aux_sym_1100 D.X wt u)
    (h0 : eval v P ≠ 0) : v ∈ aux_sym_10149 D.X wt u := by
  have p0 := norm_pos_iff.2 h0
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h (‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1)) (by positivity)
  have e0 : ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) * ‖v ∘ ι‖ ^ j < ‖eval v P‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) p0
  generalize ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) = ε at aux_sym_3657 e0
  obtain ⟨δ, δ0, hδ⟩ := c.low E aux_sym_5336 aux_sym_5555
  have nz : ∀ (l : ℂ) y, ‖(fun o => l ^ wt o * u y o) ∘ ι‖ = ‖l‖ * ‖z y‖ := fun l y => by
    rw [← norm_smul]
    exact congrArg _ (funext fun i => by simp [S.one, S.eq])
  have hO : IsOpen {x : σ → ℂ | ε * ‖x ∘ ι‖ ^ j < ‖eval x P‖ ∧ ‖x ∘ ι‖ < ‖v ∘ ι‖ + 1} :=
    (isOpen_lt (f := fun x : σ → ℂ => ε * ‖x ∘ ι‖ ^ j) (by fun_prop) P.continuous_eval.norm).inter
      (isOpen_lt (f := fun x : σ → ℂ => ‖x ∘ ι‖) (by fun_prop) continuous_const)
  have hC := (aux_sym_5555.prod (isCompact_closedBall (0 : ℂ) ((‖v ∘ ι‖ + 1) / δ))).image_of_continuousOn
    (f := fun p o => p.2 ^ wt o * u p.1 o) (continuousOn_pi.2 fun o => (continuousOn_snd.pow _).mul
      ((c.aux_decl_22 (S.aux_sym_4243 o).1.1).comp continuousOn_fst fun p hp => aux_sym_5336 hp.1))
  obtain ⟨p, hp, e⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ aux_sym_1032 (D.aux_sym_5807 M) K := by
      by_contra hn
      rw [nz, show eval _ P = _ * eval _ P from AuxNs6544.aux_sym_226 (RingHom.id ℂ) hP l (u y), norm_mul, norm_pow, mul_pow,
        mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (aux_sym_3657 y ⟨hy, hn⟩) (by positivity)) (not_le.2 a1)
    have e : (fun o => l ^ wt o * u (aux_sym_47 γ x) o) = fun o => (l * D.aux_sym_9256 (γ.1.map Int.cast) x ^ w) ^ wt o * u x o :=
      funext fun o => by rw [show u (aux_sym_47 γ x) o = _ from (S.aux_sym_4243 o).2 γ hγ x (aux_sym_5336 hx)]; ring
    rw [e] at a2 ⊢
    rw [nz] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩, c.aux_sym_4418 bs aux_sym_9054 E S aux_sym_6589⟩)
  exact ⟨p.1, aux_sym_5336 hp.1, p.2, e.symm⟩

end aux_sym_6671.aux_sym_7188.K
