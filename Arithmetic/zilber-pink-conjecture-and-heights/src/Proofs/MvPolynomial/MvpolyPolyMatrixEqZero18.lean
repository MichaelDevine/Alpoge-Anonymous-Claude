import Proofs.Matrix.MatrixSubmoduleSubgroupSubset
import Proofs.MvPolynomial.MvpolyMatrixSubgroupDefs

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2664
open Matrix Complex Set Filter Topology MvPolynomial Metric aux_sym_6671.AuxStruct23
open aux_sym_6671.aux_sym_10665 (aux_sym_364)
open AuxNs383.aux_sym_5238 (aux_sym_9434)
variable {D : AuxStruct54} {Λ : Subgroup (aux_sym_5527 D.n)}

theorem eq_zero_of_mvpoly_lem_3 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_10476 (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem aeval_eq_lem_122 {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem aux_lem_1043 {y} (h : y ∈ D.X) : D.aux_sym_5787 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
theorem aux_lem_3078 (y) : D.aux_sym_179 ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.aux_lem_29828
theorem aux_sym_4572 {M k : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (B : MvpolySubgroupComplexStruct4 D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, aux_sym_3336, p, a, -⟩ := B.aux_sym_8427 y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), aux_eq_lem_10476 p, zero_pow aux_sym_3336.ne', zero_mul])

theorem of_mvpoly_poly_lem_96 {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : aux_sym_9784 ((· ∘ Sum.inl) '' S) n) : aux_sym_9784 S n := aux_lem_13426 p Sum.inl (by
  rintro (i | i)
  · exact complex_lem_186 _ i
  obtain ⟨P, m, h⟩ := h i
  refine aux_lem_4247 _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem aux_sym_9269 (aux_sym_10261 : auxDef_369) (aux_sym_6612 : auxDef_13554) (it : AuxNs2474) (ir : D.auxDef_5201 D.X) {M k : ℕ} (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M) (f : aux_sym_929 D M Λ)
    (aux_sym_5270 : 0 < k) {κ : Type} {b : κ → ℕ} {u : aux_sym_3583 D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Λ (k * b i) fun y => u y i) : aux_sym_9784 (aux_decl_458 b u D.X) (D.aux_sym_5355 ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := aux_sym_10261 D M m0 aux_sym_9946
  obtain ⟨w, aux_sym_6643, aux_sym_4002⟩ := B.full
  have p := aux_decl_50 b (fun i => (h i).1.1) ir ⟨_, aux_sym_363 D⟩
  have aux_sym_2578 := fun i => (aux_sym_5355 D).pow_mem (h i).1 w
  have a := aux_sym_6612 D M _ Θ 𝒯 m0 aux_sym_9946 B ⊤ _ (aux_lem_1043 (aux_sym_363 D))
  rw [aux_lem_3078] at a
  generalize D.aux_sym_5355 ⊤ D.y₀ + 1 = m at a ⊢
  replace a : aux_sym_9784 (aux_decl_458 (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    of_mvpoly_poly_lem_96 (aux_decl_50 _ (Sum.rec (fun i => (B.aux_sym_5811 i).1) fun i => (aux_sym_2578 i).1) ir ⟨_, aux_sym_363 D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 aux_sym_9946 B w (k * b i) Λ _ (aux_sym_2578 i) ⟨aux_sym_6643, aux_sym_4002⟩ f (aux_lem_18473 (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine aux_lem_13426 p (fun i => i) (fun i => complex_lem_186 (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) aux_sym_6643
    have := aeval_eq_lem_122 (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) aux_sym_5270
    refine (aeval_eq_lem_122 _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((aeval_eq_lem_122 _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow aux_sym_5270.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem aux_sym_84 (fl : aux_sym_9078.mvpolyIdealComplexDef_48) (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (fr : auxDef_9268) (ch : AuxStruct23.auxDef_11976) (ho : complexContinuousNormDef_2)
    (aux_sym_10261 : auxDef_369) (aux_sym_6612 : auxDef_13554) (it : AuxNs2474) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (B : MvpolySubgroupComplexStruct4 D M Λ k θ) {u}
    (aux_sym_2578 : u ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Λ (k * b) u) {h : MvPolynomial κ ℂ} (aux_sym_3336 : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ aux_sym_1032 Λ K)
    {A} (hA : A = aux_decl_458 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨aux_sym_5270, m0, aux_sym_9946, mm, aux_sym_4243⟩ := B.aux_sym_4243
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.aux_sym_4913 ∧
      aux_sym_4778 D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ aux_sym_4243 i :) fun _ => aux_sym_2578
  have ir : D.auxDef_5201 D.X := aux_lem_3078 D.y₀ ▸ (aux_sym_10256 D ⊤ _ (aux_lem_1043 (aux_sym_363 D))).2.2.2.2.2.2.2.1
  have p := aux_decl_50 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, aux_sym_363 D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (aux_sym_9269 aux_sym_10261 aux_sym_6612 it ir m0 aux_sym_9946 mm aux_sym_5270 hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h2 ε ε0
    have aux_sym_1771 := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono aux_sym_5336
    obtain ⟨δ, δ0, hδ⟩ := aux_sym_5555.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => aux_sym_1771 (.inl i)).norm
      fun q v => norm_pos_iff.2 (aux_sym_4572 B (aux_sym_5336 v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod aux_sym_5555).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((aux_sym_1771 i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨aux_sym_7014, aux_sym_619⟩, s, s0, q, v, t⟩
        replace aux_sym_7014 : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := aux_sym_7014
        rw [a1 t, aux_eq_lem_10476 h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at aux_sym_7014
        obtain ⟨γ, g, q', v', rfl⟩ := aux_sym_3657 q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left aux_sym_7014 (by positivity)).le) (aux_sym_4572 B v)
        simp only [fun i => (hU i).2 γ g q' (aux_sym_5336 v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt aux_sym_619)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, aux_eq_lem_10476 h1, show (s, q).1 = 0 from z, zero_pow aux_sym_3336.ne', zero_mul]), q, aux_sym_5336 v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((aux_sym_5791 D ⊤ _ (aux_lem_1043 (aux_sym_363 D))).1 q ((aux_lem_3078 _).ge v)).2]
  obtain ⟨r, Φ, aux_sym_6612, aux_sym_1305, f1, f2, aux_sym_2616⟩ := complex_deriv_ne_zero_lem_5 hc co aux_sym_10256 fr ch (fun i => (aux_sym_4243 i).1.1) B.aux_sym_8220 (fun _ => aux_sym_4572 B) ⊤ q (aux_lem_1043 v)
  generalize D.aux_sym_5355 ⊤ q = m at Φ aux_sym_1305 f1 f2 aux_sym_2616 ⊢
  have r1 := lt_min aux_sym_6612 (norm_pos_iff.2 s0)
  have aux_sym_4070 : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn aux_sym_4070)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (aux_sym_4070 z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← aux_sym_1305, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := aux_sym_2616 s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem aux_decl_409 (fl : aux_sym_9078.mvpolyIdealComplexDef_48) (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (fr : auxDef_9268) (ch : AuxStruct23.auxDef_11976)
    (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (aux_sym_10261 : auxDef_369) (aux_sym_6612 : auxDef_13554) (it : AuxNs2474) : complexDef_113 := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := aux_sym_6886 D (D.aux_sym_5807 M) fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  have aux_sym_3055 := (aux_sym_9434.1 w.1).1
  refine aux_sym_9434.2 ⟨aux_sym_3055, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := (aux_sym_9434.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, aux_sym_3336, h1, h2, h3⟩ := B.aux_sym_8427 q hq
  have aux_sym_5270 := B.aux_sym_4243.1.ne'
  have a := aux_sym_84 fl hc co aux_sym_10256 aux_sym_5791 fr ch ho aux_sym_10261 aux_sym_6612 it B (u := g ^ k) ⟨(aux_sym_5355 D).pow_mem (s g1) k, fun γ u =>
    aux_lem_18473 l k γ (B.aux_sym_4243.2.2.2.1.1 u)⟩ aux_sym_3336 h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (aeval_eq_lem_122 _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => eq_zero_of_mvpoly_lem_3 (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, aux_sym_3055 u,
        Sum.rec (fun _ => by simp) fun _ => by simp [aux_sym_8244 y u, aux_sym_5270]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, aux_sym_5270] using e (.inr ()))))

end aux_sym_6671.aux_sym_2902.AuxNs2664
