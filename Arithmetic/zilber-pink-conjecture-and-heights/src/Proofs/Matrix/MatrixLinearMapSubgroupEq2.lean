import Proofs.MvPolynomial.MvpolyMatrixDet216

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex Set Filter Topology aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
open Metric
open aux_sym_2281.AuxNs3645 (aux_sym_10665)

theorem aux_sym_7737 (fr : auxDef_9268) {n : ℕ} {L : MatrixSumStruct n} {y y' : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) (h' : y' ∈ aux_sym_8060 L) (e : aux_sym_94 L y' = aux_sym_94 L y)
    (e' : aux_sym_3558 L y = aux_sym_3558 L y') : ∃ τ : aux_sym_3583 n ℂ → aux_sym_3583 n ℂ, ∀ x ∈ aux_sym_94 L y, AnalyticAt ℂ τ (AuxStruct54.co ⟨n, L, y, h⟩ y' x) ∧
      τ (AuxStruct54.co ⟨n, L, y, h⟩ y' x) = AuxStruct54.co ⟨n, L, y, h⟩ y x := by
  obtain ⟨_, T, d, _, -, aux_sym_5420, -, a⟩ := fr ⟨n, L, y, h⟩
  obtain ⟨B, _, _, _, -, -, -, b⟩ := fr ⟨n, L, y', h'⟩
  refine ⟨fun ξ => T fun i j => (AuxStruct54.e2 ⟨n, L, y', h'⟩ ξ * of B) i (finCongr e' j), fun x u => ?_⟩
  obtain ⟨-, f1, f2⟩ := (b x (e.ge u)).1
  obtain ⟨k, w, aux_sym_6643, -, aux_sym_3055⟩ := (a x u).2.2.2.2.2 (fun i j => aux_sym_304 ⟨n, L, y', h'⟩ B x i (finCongr e' j))
    ⟨u, Matrix.ext fun i j => congrFun (congrFun f1 i) (finCongr e' j),
      (rank_submatrix _ (Equiv.refl _) (finCongr e')).trans (f2.trans e'.symm)⟩
  exact ⟨AnalyticAt.comp (f := fun ξ i j => (AuxStruct54.e2 ⟨n, L, y', h'⟩ ξ * of B) i (finCongr e' j)) ((aux_sym_5420 _).2 (aux_sym_3055.trans_ne aux_sym_6643))
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (of_complex_lem_518 (D := ⟨n, L, y', h'⟩) _).mul (aux_sym_10665.const _) i _), k⟩

theorem complex_deriv_ne_zero_lem_5 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (aux_sym_10256 : F.aux_sym_3740) (fr : auxDef_9268) (ch : auxDef_11976) {D : AuxStruct54} {κ : Type} [Fintype κ]
    {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (aux_sym_5811 : ∀ i, D.aux_sym_8435 fun y => θ y i) (aux_sym_8220 : ∀ y, D.AuxNs4853 y → ∀ s : ℂ,
      (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) → ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0)
    (ne : ∀ y ∈ D.X, θ y ≠ 0) (U y) (N : D.aux_sym_5787 U y) : ∃ (r : ℝ) (Φ : (Fin (D.aux_sym_5355 U y) → ℂ) → aux_sym_3583 D.n ℝ), 0 < r ∧
      Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.aux_sym_179 U y) ∧
      (∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
        Function.Injective (fderiv ℂ (fun w : Fin (D.aux_sym_5355 U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0) := by
  have hy := N.1
  obtain ⟨e, -, c0⟩ := co D y hy
  obtain ⟨τ, t1⟩ := aux_sym_7737 fr D.mem (aux_sym_283 hy) e (aux_eq_lem_14501 hc hy)
  obtain ⟨τ', t2⟩ := aux_sym_7737 fr (aux_sym_283 hy) D.mem e.symm (aux_eq_lem_14501 hc hy).symm
  obtain ⟨-, -, -, ⟨O, o, aux_sym_2833⟩, ψ, -, aux_sym_10146⟩ := ch ⟨_, D.L, y, aux_sym_283 hy⟩
  obtain ⟨-, -, -, -, -, sl, aux_sym_3939, -⟩ := aux_sym_10256 D U y N
  replace aux_sym_2833 : D.co y '' aux_sym_94 D.L y = O ∩ LinearMap.range (D.pm y).mulVecLin := aux_sym_2833
  replace aux_sym_10146 : ∀ x ∈ aux_sym_94 D.L y, ψ (D.co y x) = x := aux_sym_10146
  replace t1 : ∀ x ∈ D.X, AnalyticAt ℂ τ (D.co y x) ∧ τ (D.co y x) = D.co D.y₀ x := t1
  replace t2 : ∀ x ∈ aux_sym_94 D.L y, AnalyticAt ℂ τ' (D.co D.y₀ x) ∧ τ' (D.co D.y₀ x) = D.co y x := t2
  rw [e] at aux_sym_2833 aux_sym_10146 t2
  have z : ad D.L ℝ 0 = 0 := map_zero (aux_sym_5248 D.L ℝ)
  have c1 : D.co y y = 0 := by
    have := (c0 0 ⟨zero_mem _, by simpa [z, Lie.aux_sym_9137] using (aux_sym_283 hy).2⟩).1
    rw [show Lie.AuxNs3026 D.L y 0 = y by simp [Lie.AuxNs3026, z]] at this
    exact this.trans (funext fun i => by simp [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_sym_135])
  obtain ⟨β, h_step_39726, h_step_6302⟩ : ∃ β : (Fin (D.aux_sym_5355 U y) → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ, Function.Injective β ∧ ∀ w, β w ∈ D.slice U y :=
    ⟨((D.slice U y).subtype ∘ₗ (Module.finBasisOfFinrankEq ℂ _ aux_sym_3939).equivFun.symm.toLinearMap).toContinuousLinearMap,
      Subtype.val_injective.comp (LinearEquiv.injective _), fun _ => Subtype.property _⟩
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.isOpen_iff.1 (o.preimage β.continuous) 0
    (mem_of_eq_of_mem (s := O) ((map_zero β).trans c1.symm) (aux_sym_2833.le ⟨y, hy, rfl⟩).1)
  have k : ∀ w ∈ ball 0 r, ψ (β w) ∈ D.X ∧ D.co y (ψ (β w)) = β w := fun w u => by
    obtain ⟨x, v, a⟩ := aux_sym_2833.ge ⟨hr u, (h_step_6302 w).2⟩
    rw [← a, aux_sym_10146 x v]
    exact ⟨v, rfl⟩
  have p0 : ψ (β 0) = y := by rw [map_zero, ← c1, aux_sym_10146 y hy]
  have d0 : DifferentiableOn ℂ (fun w => D.co D.y₀ (ψ (β w))) (ball 0 r) := DifferentiableOn.congr (f := τ ∘ β)
    (fun w u => (((k w u).2 ▸ (t1 _ (k w u).1).1.differentiableAt :).comp w β.differentiableAt).differentiableWithinAt)
    fun w u => (t1 _ (k w u).1).2.symm.trans (congrArg τ (k w u).2)
  have d1 : ∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun w => f (ψ (β w))) (ball 0 r) := fun f ⟨φ, a, a'⟩ =>
    (a.comp d0 fun w u => ⟨_, (k w u).1, rfl⟩).congr fun w u => a' _ (k w u).1
  refine ⟨r, fun w => ψ (β w), aux_sym_6612, p0, fun w u => (sl _ (k w u).1).2 ((k w u).2.symm ▸ h_step_6302 w), d1, fun s s0 => ?_⟩
  have nb := ball_mem_nhds (0 : Fin (D.aux_sym_5355 U y) → ℂ) aux_sym_6612
  obtain ⟨G, hG⟩ : DifferentiableAt ℂ (fun w => θ (ψ (β w))) 0 :=
    (differentiableOn_pi.2 fun i => d1 _ (aux_sym_5811 i)).differentiableAt nb
  have key : ∀ v (c : ℂ), ‖v‖ < r → G v = c • θ y → v = 0 := fun v c aux_sym_6589 a => by_contra fun n => by
    have m : ∀ t ∈ ball (0 : ℂ) 1, t • v ∈ ball (0 : Fin (D.aux_sym_5355 U y) → ℂ) r := fun t u => mem_ball_zero_iff.2
      ((norm_smul t v).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 u).le).trans_lt aux_sym_6589))
    have l : ∀ t : ℂ, HasDerivAt (fun t : ℂ => t • v) v t := fun t => by simpa using (hasDerivAt_id t).smul_const v
    have h0 := mem_ball_self (x := (0 : ℂ)) one_pos
    have h1 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
    have a1 := d0.comp (fun t _ => (l t).differentiableAt.differentiableWithinAt) m
    have a2 := aux_sym_8220 (fun t => ψ (β (t • v))) ⟨differentiableOn_pi.1 a1, fun t u => (k _ (m t u)).1, _, h1, fun q =>
      n (by simpa using h_step_39726 ((k _ (m _ h1)).2.symm.trans ((congrArg _ q).trans (k _ (m _ h0)).2)))⟩ c fun i => by
        rw [zero_smul, p0]
        exact (hasDerivAt_pi.1 (hG.comp_hasDerivAt_of_eq 0 (l 0) (zero_smul ℂ v).symm) i).deriv.trans (congrFun a i)
    have a3 : HasDerivAt (fun t : ℂ => D.co D.y₀ (ψ (β (t • v)))) 0 0 := hasDerivAt_pi.2 fun i =>
      (((differentiableOn_pi.1 a1 i).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).congr_deriv (a2 i)
    have aux_sym_6438 := ((t2 _ (k _ (m 0 h0)).1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 a3).unique
      ((β.hasFDerivAt.comp_hasDerivAt 0 (l 0)).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds _ one_pos)
        fun t u => (t2 _ (k _ (m t u)).1).2.trans (k _ (m t u)).2))
    exact n (h_step_39726 (aux_sym_6438.symm.trans ((map_zero _).trans (map_zero β).symm)))
  let aux_sym_4070 : (Fin (D.aux_sym_5355 U y + 1) → ℂ) →L[ℂ] (Fin (D.aux_sym_5355 U y) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hF : HasFDerivAt (fun w : Fin (D.aux_sym_5355 U y + 1) → ℂ => (s + w 0) • θ (ψ (β (Fin.tail w))))
      ((s + 0) • G.comp aux_sym_4070 + (ContinuousLinearMap.proj 0).smulRight (θ (ψ (β 0)))) 0 :=
    ((hasFDerivAt_apply 0 (0 : Fin (D.aux_sym_5355 U y + 1) → ℂ)).const_add s).smul (HasFDerivAt.comp 0 hG aux_sym_4070.hasFDerivAt)
  rw [hF.fderiv, add_zero, p0]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  replace hw : s • G (aux_sym_4070 w) + w 0 • θ y = 0 := hw
  have q : 0 < r / (‖aux_sym_4070 w‖ + 1) := by positivity
  have a := (smul_eq_zero_iff_right (ofReal_ne_zero.2 q.ne')).1 (key (((r / (‖aux_sym_4070 w‖ + 1) : ℝ) : ℂ) • aux_sym_4070 w)
    (((r / (‖aux_sym_4070 w‖ + 1) : ℝ) : ℂ) * (s⁻¹ * -w 0)) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg q.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith) (by rw [map_smul, mul_smul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hw, inv_smul_smul₀ s0]))
  rw [a, map_zero, smul_zero, zero_add] at hw
  exact funext (Fin.cases ((smul_eq_zero.1 hw).resolve_right (ne y hy)) fun i => congrFun a i)
theorem aux_sym_3955 : auxDef_8170 := fun hc co aux_sym_10256 fr ch _ _ _ _ _ _ _ _ b =>
  complex_deriv_ne_zero_lem_5 hc co aux_sym_10256 fr ch (fun i => (b.aux_sym_5811 i).1) b.aux_sym_8220 b.model.ne

theorem norm_card_iff_of_complex_lem {κ : Type} [Fintype κ] {ε : ℝ} {T : Finset κ} {x : κ → ℂ} {s : ℂ} (h : s ≠ 0) :
    ε * ‖s • x‖ ^ T.card ≤ ‖∏ i ∈ T, (s • x) i‖ ↔ ε * ‖x‖ ^ T.card ≤ ‖∏ i ∈ T, x i‖ := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, norm_smul, norm_mul, norm_pow,
    mul_pow, mul_left_comm ε]
  exact mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 h) _)
theorem aux_decl_367 : auxDef_2392 := fun ch D M κ _ θ 𝒯 M0 _ b ε ε0 => by
  obtain ⟨c1, -, cl, -⟩ := ch D
  obtain ⟨𝒞, f, aux_sym_5928, h⟩ := b.low
  have k : ∀ c ∈ 𝒞, ∀ T ∈ (𝒯 : Set (Finset κ)),
      Bornology.IsBounded {y ∈ c.set | ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖} := fun c u T v => by
    obtain ⟨Θ, ⟨a1, a2, η, aux_sym_5940, a3⟩, aux_sym_6438⟩ := h c u
    obtain ⟨B, hB⟩ := c.aux_sym_2926
    have p := (isCompact_closedBall (0 : Fin c.m → ℂ) 1).prod (c.aux_sym_1588.1.image_of_continuousOn (c1.mono c.aux_sym_1588.2))
    obtain ⟨δ, δ0, hδ⟩ := (p.of_isClosed_subset (a1.continuousOn.preimage_isClosed_of_isClosed p.isClosed
      (isClosed_le (f := fun x : κ → ℂ => ε * ‖x‖ ^ T.card) (g := fun x => ‖∏ i ∈ T, x i‖) (by fun_prop) (by fun_prop)))
      inter_subset_left).exists_forall_le' (f := fun q => ∏ j, ‖q.1 j‖) (a := 0) (by fun_prop) fun q w =>
        Finset.prod_pos fun j _ => norm_pos_iff.2 fun z => (mul_pos ε0 (pow_pos (norm_pos_iff.2 (aux_sym_6438 q w.1)) _)).not_ge
          (w.2.trans_eq ((congrArg _ (a2 q w.1 T v ⟨j, z⟩)).trans norm_zero))
    refine isBounded_iff_forall_norm_le.2 ⟨B + ∑ j, -Real.log δ * M * ‖fun i => (c.N j i : ℝ)‖, ?_⟩
    rintro y ⟨⟨t, t0, x, hx, tr⟩, w⟩
    obtain ⟨s, s0, e⟩ := (a3 x hx).self_of_nhdsWithin (c.aux_sym_1588.2 hx) _ y (fun j => by simpa using by linarith [t0 j]) tr
    have n : ∀ j, ‖aux_sym_9078.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
      rw [aux_sym_9078.ex, show 2 * Real.pi * I * (I * t j / (2 * M)) = (-(Real.pi * (t j / M)) : ℝ) by
        push_cast; linear_combination (Real.pi * (t j / M) : ℂ) * I_mul_I, norm_exp_ofReal]
    have q : ∀ j, 0 ≤ t j / M := fun j => div_nonneg (t0 j) M.cast_nonneg
    have := hδ (fun j => aux_sym_9078.ex (I * t j / (2 * M)), D.co D.y₀ x) ⟨⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (n j).trans_le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (q j))))), x, hx, rfl⟩, (norm_card_iff_of_complex_lem s0).1 (e ▸ w :)⟩
    simp only [n, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Real.log_le_iff_le_exp δ0] at this
    refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))))
    have m := Finset.single_le_sum (fun j _ => q j) (Finset.mem_univ j)
    rw [Real.norm_of_nonneg (by linarith [t0 j]), ← div_le_iff₀ (Nat.cast_pos.2 M0), div_right_comm]
    nlinarith [Real.pi_gt_three, q j]
  have aux_sym_2926 := (Bornology.isBounded_biUnion f).2 fun c u => (Bornology.isBounded_biUnion 𝒯.finite_toSet).2 (k c u)
  refine ⟨_, inter_subset_right, aux_sym_2926.isCompact_closure.inter_right cl, fun T v y u w => ?_⟩
  obtain ⟨γ, g, c, hc, t, t0, x, hx, tr⟩ := aux_sym_5928 y u
  obtain ⟨s, s0, e⟩ := (b.sep y u _ tr.1).2 ⟨γ, g, rfl⟩
  exact ⟨γ⁻¹, inv_mem g, _, ⟨subset_closure (mem_biUnion hc (mem_biUnion v ⟨⟨t, t0, x, hx, tr⟩,
    e ▸ (norm_card_iff_of_complex_lem s0).2 w⟩)), tr.1⟩, (aux_sym_3653 γ y).symm⟩

theorem aux_sym_204 : auxDef_6569 := fun lv D => by
  have a : ∀ M, 0 < M → aux_sym_929 D 1 (D.aux_sym_5807 M) := fun M h => ⟨fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u), by
    have : NeZero M := ⟨h.ne'⟩
    have : Finite (Matrix (Fin D.n) (Fin D.n) (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
    refine Subgroup.finiteIndex_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp
      (D.aux_sym_5807 1).subtype).ker) fun γ u => ((lv D M).1 γ.1).2 ⟨aux_decl_416 lv γ.2, fun i j => ?_⟩
    have := congrArg (fun g : GL (Fin D.n) (ZMod M) => g.1 i j) (MonoidHom.mem_ker.1 u)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
    exact this.trans (by simp [one_apply])⟩
  refine ⟨a, fun Γ ⟨c, T, f, h⟩ => ?_⟩
  have le : Γ ≤ D.aux_sym_5807 1 := fun γ u => aux_mem_lem_1826 lv (c γ u)
  have := (f.preimage (Subtype.val_injective (p := (· ∈ D.aux_sym_5807 1))).injOn).to_subtype
  have := Finite.of_surjective (fun x : (Subtype.val ⁻¹' T : Set (D.aux_sym_5807 1)) => (x.1 : D.aux_sym_5807 1 ⧸ Γ.subgroupOf (D.aux_sym_5807 1)))
    (QuotientGroup.forall_mk.2 fun γ => (h _ (aux_decl_416 lv γ.2)).elim fun δ u =>
      ⟨⟨⟨δ, inv_mem_iff.1 (((D.aux_sym_5807 1).mul_mem_cancel_right γ.2).1 (le u.2))⟩, u.1⟩, QuotientGroup.eq.2 u.2⟩)
  have : (Γ.subgroupOf (D.aux_sym_5807 1)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := (a 3 three_pos).2
  let N := (Γ.subgroupOf (D.aux_sym_5807 1) ⊓ (D.aux_sym_5807 3).subgroupOf (D.aux_sym_5807 1)).normalCore
  have n : ((N.map (D.aux_sym_5807 1).subtype).subgroupOf (D.aux_sym_5807 1)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ N)
  refine ⟨le, N.map (D.aux_sym_5807 1).subtype, fun _ ⟨_, u, e⟩ => e ▸ (Subgroup.normalCore_le _ u).1,
    ⟨Subgroup.map_subtype_le _, n⟩, ⟨fun _ ⟨_, u, e⟩ => e ▸ (Subgroup.normalCore_le _ u).2,
      ⟨fun z => n.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (a 3 three_pos).1 z)⟩⟩, ?_⟩
  rintro γ g _ ⟨s, u, rfl⟩
  exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s u ⟨γ, g⟩, rfl⟩

end aux_sym_6671.AuxStruct23
