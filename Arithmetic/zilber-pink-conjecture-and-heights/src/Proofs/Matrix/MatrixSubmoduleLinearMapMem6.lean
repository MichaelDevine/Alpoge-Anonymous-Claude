import Proofs.Measure.MeasurableMeasureIntegralDefs12
import Proofs.Padic.PadicMatrixSubmoduleEq2
import Proofs.MvPolynomial.MvpolyMatrixComplex62
import Proofs.Polynomial.PolyMatrixTrace4
import Proofs.Padic.PadicMatrixTraceEq
import Proofs.Measure.MeasurableMeasureMatrix19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L Asymptotics
open NormedSpace (exp)
open W (aux_sym_11009 aux_sym_1372)
section
variable {𝔸 ι : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸)) {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → 𝔸} {X Y : 𝔸}
include cl
theorem aux_decl_142 (m : ∀ᶠ i in l, exp (x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) : exp X ∈ C := by
  have t := (tendsto_nat_floor_div_atTop.comp hr).smul h
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [m, hr.eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  exact pow_mem a _
theorem aux_sym_4477 (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) (t : ℝ) :
    exp (t • X) ∈ C := by
  rcases lt_trichotomy t 0 with n | rfl | p
  · exact aux_decl_142 cl (.of_forall fun i => (m i).2) (hr.const_mul_atTop (neg_pos.2 n)) (by simpa [mul_smul] using h.const_smul t)
  · simpa using one_mem C
  · exact aux_decl_142 cl (.of_forall fun i => (m i).1) (hr.const_mul_atTop p) (by simpa [mul_smul] using h.const_smul t)
theorem exp_mem_lem_7 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have d : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X + Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  have e : exp ((0 : ℝ) • X) * exp ((0 : ℝ) • Y) = exp 0 := by simp
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  exact aux_decl_142 cl (((e ▸ d.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually h.eventually_right_inverse |>.mono fun t a =>
    a.symm ▸ mul_mem (hX t) (hY t)) tendsto_inv_nhdsGT_zero k
end
section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {C : Submonoid (aux_sym_5046 n ℝ)} (cl : IsClosed (C : Set (aux_sym_5046 n ℝ))) {X Y : aux_sym_5046 n ℝ}
include cl
theorem exp_mem_of_tendsto_nhds_lem {r : ℕ → ℝ} {x : ℕ → aux_sym_5046 n ℝ} (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r atTop atTop)
    (h : Tendsto (fun i => r i • x i) atTop (𝓝 X)) (t : ℝ) : exp (t • X) ∈ C := aux_sym_4477 cl m hr h t
theorem exp_mem_lem_23 (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := exp_mem_lem_7 cl hX hY
end

theorem aux_lem_20402 {D : AuxStruct54} {g g' : aux_sym_5046 D.n ℝ} (a : aux_sym_10576 D.L g) (i : g * g' = 1) {x} (hx : x ∈ D.X) (f : g *ᵥ x = x) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => g ^ (N k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, -, hK⟩ := aux_sym_4730.aux_sym_5800.aux_sym_6188 D
  have b : ∀ {g g' : aux_sym_5046 D.n ℝ}, aux_sym_10576 D.L g → g * g' = 1 → g *ᵥ x = x → ∀ k : ℕ, g ^ k ∈ Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (K * ((1 + ‖x‖) * (1 + ‖x‖))) := fun {g g'} a i f k p _ q _ => by
    have : g ^ k *ᵥ x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, f, ih]
    exact abs_le.1 ((hK _ ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one k i), E.AuxNs4262.aux_lem_987 a k⟩ x hx p q).trans_eq (by rw [this]))
  have c := isCompact_univ_pi fun _ : Fin D.n => isCompact_univ_pi fun _ : Fin D.n =>
    isCompact_Icc (a := -(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (b := K * ((1 + ‖x‖) * (1 + ‖x‖)))
  have i' := mul_eq_one_comm.1 i
  obtain ⟨⟨A, A'⟩, -, φ, aux_sym_1403, t⟩ := IsCompact.tendsto_subseq (X := aux_sym_6047 D.n × aux_sym_6047 D.n) (c.prod c)
    (x := fun k => (of.symm (g ^ k), of.symm (g' ^ k))) fun k =>
    ⟨b a i f k, b (a.aux_decl_130 i) i' (by nth_rewrite 1 [← f]; rw [mulVec_mulVec, i', one_mulVec]) k⟩
  have t1 : Tendsto (fun k => g ^ φ k) atTop (𝓝 (of A)) := t.fst_nhds
  have t2 : Tendsto (fun k => g' ^ φ k) atTop (𝓝 (of A')) := t.snd_nhds
  choose N hN using fun k => Nat.exists_eq_add_of_lt (aux_sym_1403 (Nat.lt_succ_self k))
  refine ⟨N, tendsto_nhds_unique ((t1.mul t2).congr fun k => pow_mul_pow_eq_one _ i) tendsto_const_nhds ▸
    ((t1.comp (tendsto_add_atTop_nat 1)).mul t2).congr fun k => ?_⟩
  rw [Function.comp, show φ (k + 1) = N k + 1 + φ k by have := hN k; simp only [Nat.succ_eq_add_one] at this; omega, pow_add _ _ (φ k),
    mul_assoc, pow_mul_pow_eq_one _ i, mul_one]

theorem subset_of_submonoid_exp_lem (gp : auxDef_144) {D : AuxStruct54} {C : Submonoid (aux_sym_5046 D.n ℝ)} (cl : IsClosed (C : Set (aux_sym_5046 D.n ℝ))) (top : ∀ v, exp (ad D.L ℝ v) ∈ C) :
    aux_sym_11009 D ⊆ C := by
  obtain ⟨-, -, aux_sym_8244, aux_sym_10718, -⟩ := gp D
  have nb : ∀ᶠ g in 𝓝[{g | N.AuxNs120 D g}] 1, g ∈ C := mem_of_superset (aux_sym_10718 _ univ_mem) (by
    rintro _ ⟨v, -, rfl⟩
    exact top v)
  refine fun g m => isPreconnected_connectedComponentIn.induction₂' (fun a b => a ∈ C → b ∈ C) (fun a aux_sym_9440 => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) (aux_mem_lem_2068 D) m (one_mem C)
  by_cases h : a ∈ C
  · have : Tendsto (a⁻¹ * ·) (𝓝[aux_sym_11009 D] a) (𝓝[{g | N.AuxNs120 D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨nonsing_inv_mul a (aux_sym_8244 a aux_sym_9440).1.1.1 ▸ ((continuous_const_mul _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun b aux_sym_9404 => (aux_sym_8244 _ ((aux_sym_8244 _ (aux_sym_8244 a aux_sym_9440).2.1).2.2 b aux_sym_9404)).1.1⟩
    exact (this.eventually nb).mono fun b k => ⟨fun _ => mul_nonsing_inv_cancel_left a b (aux_sym_8244 a aux_sym_9440).1.1.1 ▸ mul_mem h k, fun _ => h⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (cl.isOpen_compl.mem_nhds h) fun b k => ⟨fun p => (h p).elim, fun p => (k p).elim⟩)
theorem aux_lem_29618 (gp : auxDef_144) (aux_sym_1289 : aux_sym_5566.aux_sym_9564) {D : AuxStruct54} {M : ℕ} {τ : aux_sym_5046 D.n ℚ} (sp : W.auxDef_194 D) (M0 : 0 < M) (iso : D.AuxNs199 D τ) {x} (hx : x ∈ D.X)
    (fx : aux_sym_1372 τ *ᵥ x = x) (aux_sym_1319 : ¬ IsOfFinOrder τ) {C : Submonoid (aux_sym_5046 D.n ℝ)} (cl : IsClosed (C : Set (aux_sym_5046 D.n ℝ))) (m1 : aux_sym_1372 τ ∈ C)
    (aux_sym_1112 : ∀ γ ∈ D.aux_sym_5807 M, aux_sym_7426 ℝ γ ∈ C) : aux_sym_11009 D ⊆ C := by
  obtain ⟨-, -, -, aux_sym_10718, -⟩ := gp D
  obtain ⟨c, hc⟩ : ∃ c : Submodule ℝ (aux_sym_3583 D.n ℝ), ∀ v, v ∈ c ↔ ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C :=
    ⟨⟨⟨⟨{v | ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C}, fun a b t => by
      rw [aux_sym_5935, smul_add]; exact exp_mem_lem_23 cl (fun s => by rw [smul_smul]; exact a _) fun s => by rw [smul_smul]; exact b _⟩,
      fun t => by simpa [aux_eq_zero_lem_1359] using one_mem C⟩, fun s v a t => by rw [aux_sym_8511, smul_smul]; exact a _⟩, fun _ => Iff.rfl⟩
  have id := aux_sym_1289 D M ℝ M0 (aux_sym_6929.AuxNs1318.aux_sym_6833 sp) c fun γ m v a => (hc _).2 fun t => by
    have := mul_mem (mul_mem (aux_sym_1112 γ m) ((hc v).1 a t)) (aux_sym_1112 _ (inv_mem m))
    rwa [← inv_eq_right_inv (aux_eq_lem_10532 γ).1, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 γ).1), inv_eq_right_inv (aux_eq_lem_10532 γ).1,
      mul_smul_comm, smul_mul_assoc, ← aux_eq_lem_8366 (((aux_lem_8125 D M).1 γ).1 m).1] at this
  suffices top : c = ⊤ from subset_of_submonoid_exp_lem gp cl fun v => by simpa using (hc v).1 (top.ge trivial) 1
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := ℝ) D.mem
  have aux_sym_4208 : ∀ v, ∀ b ∈ o c, ad D.L ℝ v *ᵥ b ∈ o c := fun v b m => (aux_sym_9003 _ _).2 fun w a =>
    neg_eq_zero.1 ((aux_eq_lem_8861 v w b).symm.trans ((aux_sym_9003 _ _).1 m _ (id v w a)))
  have aux_sym_8253 : ∀ b ∈ c, b ∈ o c → b = 0 := fun b m m' => by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, (aux_sym_9003 _ _).1 (by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem m' (Submodule.smul_mem _ _ (aux_sym_4208 _ _ (aux_sym_4208 _ _ m')))) b m, neg_zero])
  have cm : ∀ u ∈ c, ∀ b ∈ o c, Commute (ad D.L ℝ u) (ad D.L ℝ b) := fun u m b m' => sub_eq_zero.1 (by
    rw [← aux_eq_lem_5927, aux_sym_8253 _ (by rw [aux_eq_lem_10312]; exact neg_mem (id b u m)) (aux_sym_4208 u b m'), aux_eq_zero_lem_1359])
  have aux_sym_3459 : ∀ V, (∀ b ∈ o V, b = 0) → V = ⊤ := fun V h => eq_top_iff.2 fun v _ => aux_sym_6212 V ▸ (aux_sym_9003 _ _).2 fun b m => by rw [h b m, zero_dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ, ∀ v, P v ∈ o c ∧ v - P v ∈ c := by
    have := aux_sym_3459 (o c ⊔ c) fun b m => aux_sym_8253 b (aux_sym_6212 c ▸ (aux_sym_9003 _ _).2 fun w a => (aux_sym_9003 _ _).1 m w (Submodule.mem_sup_left a))
      ((aux_sym_9003 _ _).2 fun w a => (aux_sym_9003 _ _).1 m w (Submodule.mem_sup_right a))
    obtain ⟨R, e⟩ := ((o c).subtype.coprod c.subtype).exists_rightInverse_of_surjective (by
      rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])
    exact ⟨(o c).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ R, fun v => ⟨(R v).1.2,
      Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun e v).symm) (R v).2.2⟩⟩
  have a : aux_sym_10576 D.L (aux_sym_1372 τ) := aux_eq_lem_6556 iso.2.2
  have i := mul_nonsing_inv (aux_sym_1372 τ) ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (matrix_subset_lem iso).1.1))
  obtain ⟨N', h_step_55454⟩ := aux_lem_20402 a i hx fx
  have aux_sym_9946 : (aux_sym_1372 τ)⁻¹ ∈ C := cl.mem_of_tendsto (one_mul (aux_sym_1372 τ)⁻¹ ▸ h_step_55454.mul_const _) (.of_forall fun k => by
    rw [pow_succ, mul_assoc, i, mul_one]; exact pow_mem m1 _)
  have ap : ∀ k : ℕ, ∃ j : ℕ, ∃ v ∈ Metric.ball (0 : aux_sym_3583 D.n ℝ) (1 / (k + 1)), exp (ad D.L ℝ v) = aux_sym_1372 τ ^ (j + 1) := fun k =>
    (((tendsto_nhdsWithin_iff (s := {g | N.AuxNs120 D g})).2 ⟨h_step_55454, .of_forall fun k => ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one _ i), E.AuxNs4262.aux_lem_987 a _⟩⟩).eventually
      (aux_sym_10718 _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists.elim fun j h => ⟨_, h⟩
  choose j v v1 v2 using ap
  obtain ⟨k, z⟩ : ∃ k, P (v k) = 0 := by
    by_contra! n
    have aux_sym_8248 : Tendsto (fun k => ‖P (v k)‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((P.continuous_of_finiteDimensional.tendsto 0).comp (squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (v1 k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).norm, .of_forall fun k => norm_pos_iff.2 (n k)⟩
    obtain ⟨w, aux_sym_3055, φ, aux_sym_1403, t⟩ := (isCompact_sphere (0 : aux_sym_3583 D.n ℝ) 1).tendsto_subseq (x := fun k => ‖P (v k)‖⁻¹ • P (v k)) fun k =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (n k))
    refine Metric.ne_of_mem_sphere aux_sym_3055 one_ne_zero (aux_sym_8253 w ((hc w).2 (exp_mem_of_tendsto_nhds_lem cl (x := fun k => ad D.L ℝ (P (v (φ k)))) (fun k => ?_)
      (tendsto_inv_nhdsGT_zero.comp (aux_sym_8248.comp aux_sym_1403.tendsto_atTop)) ((((aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.tendsto w).comp t).congr
        fun k => aux_sym_8511 _ _))) ((o c).closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => (o c).smul_mem _ (hP _).1)))
    have u := (hc _).1 (hP (v (φ k))).2
    have q : Commute (ad D.L ℝ (v (φ k) - P (v (φ k)))) (ad D.L ℝ (v (φ k))) := by
      simpa [← aux_sym_5935] using (Commute.refl _).add_right (cm _ (hP (v (φ k))).2 _ (hP (v (φ k))).1)
    have p1 := mul_mem (u (-1)) (pow_mem m1 (j (φ k) + 1))
    have p2 := mul_mem (u 1) (pow_mem aux_sym_9946 (j (φ k) + 1))
    rw [← v2, neg_one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_left, aux_sym_6328, neg_sub, sub_add_cancel] at p1
    rw [inv_pow', ← v2, ← Matrix.exp_neg, one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_right, aux_sym_6328, ← sub_eq_add_neg,
      sub_sub_cancel_left] at p2
    exact ⟨p1, p2⟩
  have aux_sym_6762 : ∀ b ∈ o c, aux_sym_4062 (τ ^ (j k + 1)) *ᵥ b = b := fun b m => aux_injective_lem_139 D.mem (by
    rw [show aux_sym_4062 (τ ^ (j k + 1)) = exp (ad D.L ℝ (v k)) from (map_pow (E.AuxNs4262.aux_decl_38 ℝ) τ _).trans (v2 k).symm, (exp_lem_16 _).aux_eq_lem_13733 (exp_eq_lem_88 _),
      (cm _ (by simpa [z] using (hP (v k)).2) b m).exp_left.eq, mul_assoc, exp_eq_lem_88, mul_one])
  obtain h | h := sp.2 (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}) fun y w m => by
    refine (Submodule.span_le (p := Submodule.comap (ad D.L ℚ y).mulVecLin
      (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}))).2 ?_ m
    rintro _ ⟨b, m, φ, rfl⟩
    exact Submodule.subset_span ⟨_, aux_sym_4208 (aux_sym_8218 y) b m, φ, by rw [aux_eq_lem_11692, eq_of_matrix_linear_map_lem_13]; rfl⟩
  · exact aux_sym_3459 c fun b m => (aux_lem_31391 (U := ⊥) (W := ⊥)).2 (fun y e => by rw [show y = 0 from e]; exact _root_.funext fun _ => Rat.cast_zero)
      (aux_lem_33201.2 fun φ => h.le (Submodule.subset_span ⟨b, m, φ, rfl⟩))
  refine (aux_sym_1319 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (j k).succ_pos, mulVec_injective (_root_.funext fun y => ?_)⟩)).elim
  refine (Submodule.span_le (p := LinearMap.eqLocus (τ ^ (j k + 1)).mulVecLin (1 : aux_sym_5046 D.n ℚ).mulVecLin)).2 ?_ (h.ge (x := y) trivial)
  rintro _ ⟨b, m, φ, rfl⟩
  exact (eq_of_matrix_linear_map_lem_13 φ _ b).symm.trans (by rw [aux_sym_6762 b m]; exact (one_mulVec _).symm)
theorem aux_sym_3463 : auxDef_10593 := by
  intro gp aux_sym_1289 D M τ sp M0 iso ⟨_, hx, fx⟩ aux_sym_1319
  have m := Submonoid.subset_closure (s := insert τ (aux_sym_3395 '' D.aux_sym_5807 M))
  generalize Submonoid.closure (insert τ (aux_sym_3395 '' D.aux_sym_5807 M)) = S at m ⊢
  have e : ((S.map (E.AuxNs4262.aux_decl_38 ℝ)).topologicalClosure : Set (aux_sym_5046 D.n ℝ)) = closure (aux_sym_1372 '' S) := congrArg closure (Submonoid.coe_map _ _)
  rw [← e]
  exact aux_lem_29618 gp aux_sym_1289 sp M0 iso hx fx aux_sym_1319 (Submonoid.isClosed_topologicalClosure _) (e.ge (subset_closure ⟨_, m (Set.mem_insert _ _), rfl⟩))
    fun γ g => e.ge (subset_closure ⟨_, m (Set.mem_insert_of_mem _ ⟨γ, g, rfl⟩), E.PadicMatrixNs.aux_eq_lem_14678 γ⟩)

end aux_sym_6671.aux_sym_10278.M
