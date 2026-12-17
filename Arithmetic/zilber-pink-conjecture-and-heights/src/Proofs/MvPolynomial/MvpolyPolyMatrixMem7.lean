import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff5
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs674
open aux_sym_6671 Matrix MvPolynomial aux_sym_6671.W aux_sym_6671.W.AuxNs3346 aux_sym_6671.aux_sym_7188 aux_sym_6671.aux_sym_7188.A aux_sym_6671.aux_sym_7188.K Filter Topology
open aux_sym_9078 (aux_sym_5591)

theorem aux_lem_27812 {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : aux_sym_5085 X s p) : p ∈ aux_sym_1100 X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (AuxNs6544.aux_sym_226 (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : AuxStruct54} {M w : ℕ} {σ : Type} [Fintype σ] {u : aux_sym_3583 D.n ℝ → σ → ℂ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}
theorem aux_sym_3519 (aux_sym_6643 : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {k : ℕ} (h_step_4978 : ∀ i, D.AuxStruct153 M (k * 1) (θ · i)) {v : σ → ℂ} (aux_sym_6589 : v ∈ aux_sym_1100 D.X 1 u) :
    ∃ v' ∈ aux_sym_1100 D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => aux_sym_6589 F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine aux_lem_23215 hT aux_sym_6643 ?_
      rw [← map_pow (aux_sym_3475 D.X _ _)]
      refine aux_lem_29077 (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := aux_sym_7250 (h_step_4978 i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (aux_sym_3475 D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l aux_sym_6643
    have := aux_iff_lem_883.1 hF _ ⟨y, hy, l, rfl⟩
    rw [aeval_eq_lem_122] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem aux_sym_4418 (c : AuxStruct245 D β cd) (aux_sym_9054 : mvpolyIdealComplexDef_3) {r' : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (aux_sym_6643 : 0 < w) (aux_sym_4243 : ∀ o, D.AuxStruct153 M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    aux_sym_1100 D.X 1 u ⊆ closure (aux_sym_10149 D.X 1 u) := by
  classical
  intro v aux_sym_6589
  obtain ⟨k, aux_sym_5270, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  have h_step_4978 : ∀ i, D.AuxStruct153 M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : aux_sym_7188.K.aux_sym_9860 M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ aux_sym_4243 o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : aux_sym_3583 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.aux_sym_94 (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.aux_sym_4243 _
    · rw [mul_comm]; exact h_step_4978 _
  obtain ⟨v', v1, v2⟩ := aux_sym_3519 aux_sym_6643 it h_step_4978 aux_sym_6589
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨T, t1, t2⟩ := b.model.aux_sym_4076 _ aux_sym_10665.P.aux_sym_4150
  have h1 := aux_sym_9054 _ _ (RingHom.ker_isPrime (aux_sym_3475 D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := aux_iff_lem_883.1 h _ ⟨_, aux_sym_10665.P.aux_sym_4150, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (aux_iff_lem_883.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact of_complex_eval_lem_2 S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (aux_iff_lem_883.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem aux_sym_8914 : auxDef_4894 := fun bs aux_sym_9054 aux_sym_1028 f1 D M w κ _ s M0 d3 aux_sym_6643 ⟨aux_sym_4243, aux_sym_3558⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := ex aux_sym_1028 hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, aux_sym_5270, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := aux_sym_3558 k _ (mul_one k ▸ aux_sym_7250 ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow aux_sym_5270.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, aux_sym_1247⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 aux_sym_6643 (fun _ => aux_sym_4243 _) fun k f h => (aux_sym_3558 k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 aux_sym_1247
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K aux_sym_5336 aux_sym_5555 aux_sym_3657 hp e0 => ?_⟩
  have aux_sym_1771 : ContinuousOn s K := (continuousOn_pi.2 fun i => c.aux_decl_22 (aux_sym_4243 i).1.1).mono aux_sym_5336
  obtain ⟨δ, δ0, hδ⟩ := aux_sym_5555.exists_forall_le' aux_sym_1771.norm fun k hk => norm_pos_iff.2 (nz k (aux_sym_5336 hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (aux_sym_5555.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (aux_sym_1771.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ aux_sym_1032 (D.aux_sym_5807 M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (aux_sym_3657 y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (aux_sym_47 γ x) = D.aux_sym_9256 (γ.1.map Int.cast) x ^ w • s x from funext fun o => (aux_sym_4243 o).2 γ hγ x (aux_sym_5336 hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        aux_sym_4418 c aux_sym_9054 b aux_sym_6643 aux_sym_4243 (fun k f h => aux_sym_1247 _ _ k f (aux_sym_6529.AuxNs5161.aux_sym_5190 M0 d3) (aux_sym_6529.AuxNs5161.aux_iff_lem_1079.2 h)) (nz _ aux_sym_10665.P.aux_sym_4150) (aux_lem_27812 hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end aux_sym_4729.aux_sym_6445.AuxNs674
