import Proofs.MvPolynomial.MvpolyMatrixRingHom43

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816 aux_decl_266)
open aux_sym_2962 (complexEventuallyNhdsDef_25)
variable {D : AuxStruct54} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y : aux_sym_3583 D.n ℝ}
  {u : aux_sym_3583 D.n ℝ → σ → ℂ} {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ}
variable (c : AuxStruct245 D β cd)
include c
theorem aux_sym_8220 (aux_sym_10261 : auxDef_369) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (W : AuxStruct23.aux_sym_7418 D M η w) (m : y ∈ D.X) : ∃ I, aux_sym_6671.W.aux_decl_357 D β (fun x => η x ∘ I) y ≠ 0 := by
  refine aux_sym_14 (fun i => row β (η · i) y) fun ξ h => ?_
  obtain ⟨r', θ, 𝒯, B⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨k, h_step_14263⟩ := B.full
  obtain ⟨o, n : θ y o ≠ 0⟩ := Function.ne_iff.1 (B.model.ne y m)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero W.1.ne'
  have G := aux_sym_7250 (aux_lem_5866 h_step_14263 o) w
  have e : ∀ l, ξ 0 * k * (θ y o ^ w * θ y l) + (θ y o ^ w * ∑ a, ξ a.succ * aux_decl_266 D (β a) (θ · l) y +
      θ y l * ∑ a, ξ a.succ * aux_decl_266 D (β a) (θ · o ^ w) y) = 0 := fun l => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (W.2 k _).1 (Nat.succ_mul w k ▸ aux_lem_6664 G (aux_lem_5866 h_step_14263 l))
    have := congrArg (· ⬝ᵥ ξ) (aux_sym_7523 c (fun i => (aux_lem_5866 W i).1.1) aux_sym_1323 m)
    simp only [sum_dotProduct, smul_dotProduct, h, smul_zero, Finset.sum_const_zero, ← c.aux_eq_lem_3894 aux_sym_1492 m, ← aux_sym_1492 y m,
      c.aux_eq_lem_12450 G.1.1 (aux_lem_5866 h_step_14263 l).1.1 m] at this
    rw [dotProduct, Fin.sum_univ_succ] at this
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by rw [Fin.cons_zero]; ring) (Finset.sum_congr rfl fun a _ => by rw [Fin.cons_succ]; ring)
  suffices t : Fin.tail ξ = 0 by
    have t' : ∀ a : Fin (aux_decl_190 D), ξ a.succ = 0 := congrFun t
    exact funext (Fin.cases (by simpa [t', n, h_step_14263.1.ne'] using e o) t')
  by_contra t
  obtain ⟨ε, e0, e1⟩ := Metric.eventually_nhds_iff_ball.1 (Tendsto.eventually (f := fun s : ℂ => cd y + s • Fin.tail ξ)
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)) (c.op.eventually_mem (c.inv y m).1))
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = (ε : ℂ) • Fin.tail ξ := ⟨_, rfl⟩
  have v0 : v ≠ 0 := aux_sym_6589 ▸ smul_ne_zero (by simpa using e0.ne') t
  have a1 : ∀ s ∈ Metric.ball (0 : ℂ) 1, cd y + s • v ∈ aux_sym_7188.aux_sym_1797 D β := fun s q => by
    rw [aux_sym_6589, smul_smul]
    exact e1 _ (by simpa [abs_of_pos e0] using mul_lt_of_lt_one_left e0 (mem_ball_zero_iff.1 q))
  have a2 : ∀ i, ∀ s ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (aux_sym_7188.aux_sym_283 D β (cd y + s • v)) i = (∑ a, cd y a • β a) i + s * (∑ a, v a • β a) i :=
    fun i s q => by
      rw [← c.co _ (c.mem _ (a1 s q)).1, (c.mem _ (a1 s q)).2]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := B.aux_sym_8220 (fun s => aux_sym_7188.aux_sym_283 D β (cd y + s • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (a2 i), fun s q => (c.mem _ (a1 s q)).1,
    1 / 2, by simp; norm_num, fun z => v0 (by
      have := ((c.mem _ (a1 _ (by simp; norm_num))).2.symm.trans (congrArg cd z)).trans (c.mem _ (a1 0 (by simp))).2
      simpa using this)⟩ (-ε * (ξ 0 * k + (∑ a, ξ a.succ * aux_decl_266 D (β a) (θ · o ^ w) y) / θ y o ^ w)) fun l => by
    have d1 := ((c.aux_sym_5420 (aux_lem_5866 h_step_14263 l).1.1 _ (c.inv y m).1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (cd y)) (by simp)).deriv
    refine d1.trans ?_
    rw [one_smul, zero_smul, add_zero, (c.inv y m).2, aux_sym_6589, map_smul, pi_eq_sum_univ' (Fin.tail ξ), map_sum]
    simp only [map_smul, ← c.aux_decl_204 (aux_lem_5866 h_step_14263 l).1.1 m, smul_eq_mul, Fin.tail]
    have := div_mul_cancel₀ (∑ a, ξ a.succ * aux_decl_266 D (β a) (θ · o ^ w) y) (pow_ne_zero w n)
    exact mul_left_cancel₀ (pow_ne_zero w n) (by linear_combination ε * e l + ε * θ y l * this)
  refine v0 (funext (Fintype.linearIndependent_iff.1 c.bs.1 v (funext fun i => Eq.trans ?_ (this i))))
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) (a2 i))]
  simp
end aux_sym_4729.aux_sym_6445.AuxNs3854
