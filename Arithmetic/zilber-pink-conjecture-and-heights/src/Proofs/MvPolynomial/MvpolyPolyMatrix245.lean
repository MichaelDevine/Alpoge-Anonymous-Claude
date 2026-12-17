import Proofs.MvPolynomial.MvpolyPolyMatrixLe33
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero18
import Proofs.MvPolynomial.MvpolyPolySubmoduleNeZero5
import Proofs.NumberField.NumberFieldMvpolyPoly134
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
open AuxStruct23 (aux_decl_458 aux_sym_929 aux_sym_4778)
variable {D : AuxStruct54} {κ : Type}

theorem co (z : κ → ℂ) (P : MvPolynomial κ ℂ) (d : ℕ) :
    (aeval (fun i => Polynomial.C (z i) * Polynomial.X) P).coeff d = eval z (homogeneousComponent d P) := by
  have e : ∀ P, aeval (fun i => Polynomial.C (z i)) P = Polynomial.C (eval z P) := fun P =>
    (comp_aeval_apply z (Polynomial.CAlgHom (R := ℂ)) P).symm
  conv_lhs => rw [← P.sum_homogeneousComponent]
  simp only [map_sum, aux_sym_10665.AuxNs317.aeval_eq_of_mvpoly_lem_2 _ _ (homogeneousComponent_isHomogeneous _ P), e, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
theorem aux_sym_1783 (z : κ → ℂ) (l : ℂ) : (Polynomial.evalRingHom l).comp (aeval fun i => Polynomial.C (z i) * Polynomial.X).toRingHom =
    eval (l • z) := ringHom_ext (fun c => by simp) fun i => by simpa using mul_comm _ _
theorem aux_sym_874 {p : Polynomial ℂ} (h : ∀ l ≠ 0, p.eval l = 0) : p = 0 :=
  p.eq_zero_of_infinite_isRoot ((Set.finite_singleton 0).infinite_compl.mono h)
theorem aux_sym_5019 {A : Type} {Y : Set A} {z : A → κ → ℂ} (i : AuxNs292 Y z) {P : MvPolynomial κ ℂ}
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → eval (l • z y) P = 0) : P = 0 := by
  rw [← P.sum_homogeneousComponent]
  exact Finset.sum_eq_zero fun d _ => i d _ (homogeneousComponent_isHomogeneous d P) fun y m => by
    rw [← co, aux_sym_874 (p := aeval (fun i => Polynomial.C (z y i) * Polynomial.X) P) fun l n =>
      (RingHom.congr_fun (aux_sym_1783 _ l) P).trans (h y m l n), Polynomial.coeff_zero]
theorem hint {A : Type} {Y : Set A} {z : A → κ → ℂ} {f : A → ℂ} {k : ℕ} {Q : Polynomial (MvPolynomial κ ℂ)} (m : Q.Monic)
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → Q.eval₂ (eval (l • z y)) (l ^ k * f y) = 0) : Int Y Set.univ k f z := by
  let c := fun i => homogeneousComponent ((Q.natDegree - i) * k) (Q.coeff i)
  have e : ∀ i, (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (c i)).coeff i = c i := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · simp only [c, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), map_zero]
  have e1 := (e Q.natDegree).trans (show _ = 1 by simp [c, m.coeff_natDegree])
  have l := Polynomial.natDegree_sum_le_of_forall_le (n := Q.natDegree) (Finset.range (Q.natDegree + 1))
    (fun i => Polynomial.monomial i (c i)) fun i a => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 a))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ l e1, fun i => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [e, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l (e1.trans_ne one_ne_zero)]
    exact homogeneousComponent_isHomogeneous _ _
  have := congrArg (·.coeff (Q.natDegree * k)) (aux_sym_874 (p := Q.eval₂ (aeval fun i => Polynomial.C (z y i) * Polynomial.X).toRingHom
    (Polynomial.monomial k (f y))) fun l n => (Polynomial.hom_eval₂ Q _ (Polynomial.evalRingHom l) _).trans (by
      rw [aux_sym_1783, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm, h y a l n]))
  simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff, Polynomial.monomial_pow, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_finset_sum, ← this]
  refine Finset.sum_congr rfl fun i t => ?_
  rw [Polynomial.eval₂_monomial, ← co, ← Polynomial.coeff_mul_monomial _ (k * i), mul_comm k, ← add_mul,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 t))]
  rfl
theorem aux_sym_5928 [Fintype κ] {ι : Type} [Countable ι] (v : ι → κ → ℂ) (h : ∀ β, ∃ i, v i ⬝ᵥ β = 0) : ∃ i, v i = 0 :=
  (nonempty_interior_of_iUnion_of_closed (fun i => (LinearMap.ker (dotProductBilin ℂ ℂ (v i))).closed_of_finiteDimensional)
    (Set.eq_univ_of_forall fun β => Set.mem_iUnion.2 (h β))).imp fun i n => dotProduct_eq_zero _ fun β =>
      (Submodule.eq_top_of_nonempty_interior' _ n).ge (Submodule.mem_top (x := β))
theorem mvpoly_poly_mem_of_ideal_lem (H : Z.mvpolyPolyIdealDef_3) {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) {h} (hn : h ∉ P) (i : κ → σ) (j : σ)
    (aux_sym_2926 : ∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → (∀ a, ‖y (i a)‖ ≤ B) → ‖y j‖ ≤ C) :
    ∃ Q : Polynomial (MvPolynomial κ ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P := by
  obtain ⟨Q, aux_sym_1403, ev⟩ := H σ P (X j * h) h (Set.range i) pr hn fun B => (aux_sym_2926 B).imp fun C c y hy ne b => by
    rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X]
    exact c y hy ne fun a => b _ ⟨a, rfl⟩
  let g : Set.range i → κ := fun r => r.2.choose
  have hg : ∀ r, i (g r) = r := fun r => r.2.choose_spec
  refine ⟨Q.map (rename g).toRingHom, aux_sym_1403.map _, (pr.mem_or_mem (x := h) ?_).resolve_left hn⟩
  rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro y hy
  show eval y _ = 0
  rw [map_mul]
  rcases eq_or_ne (eval y h) 0 with z | ne
  · rw [z, zero_mul]
  have := ev y hy ne
  rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X] at this
  have q : (eval y).comp ((rename i : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom.comp (rename g).toRingHom) =
      eval fun r : Set.range i => y r := ringHom_ext (fun _ => by simp) fun r => by simp [hg]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, eval_X, q, this, mul_zero]
theorem of_complex_lem_270 {σ : Type} (i : κ → σ) (x : σ → ℂ) (Q : Polynomial (MvPolynomial κ ℂ)) (g : MvPolynomial σ ℂ) :
    eval x (Q.eval₂ (rename i).toRingHom g) = Q.eval₂ (eval (x ∘ i)) (eval x g) := by
  rw [Polynomial.hom_eval₂]; congr 1; exact ringHom_ext (fun _ => by simp) fun r => by simp
theorem aux_sym_8220 {e r : ℕ} {F : (Fin e → ℂ) → Fin r → ℂ} {ρ : ℝ} (aux_sym_9724 : 0 < ρ) (h : ∀ j, DifferentiableOn ℂ (F · j) (Metric.ball 0 ρ))
    (i : Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0)) :
    ∃ L : Matrix (Fin (e + 1)) (Fin r) ℂ, ∀ P : MvPolynomial _ ℂ, (∀ s : ℂ, s ≠ 0 → ∀ v ∈ Metric.ball 0 ρ,
      eval (L *ᵥ (s • F v)) P = 0) → P = 0 := by
  obtain ⟨L, hL⟩ := (fderiv ℂ _ 0).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  refine ⟨LinearMap.toMatrix' L, fun P aux_sym_918 => by_contra fun P0 => ?_⟩
  have aux_sym_4070 : Differentiable ℂ fun v : Fin (e + 1) → ℂ => (Fin.tail v : Fin e → ℂ) := differentiable_pi.2 fun i => differentiable_apply _
  have U : {v : Fin (e + 1) → ℂ | Fin.tail v ∈ Metric.ball 0 ρ} ∈ nhds 0 :=
    aux_sym_4070.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ aux_sym_9724)
  have aux_sym_5420 : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0 := analyticAt_pi_iff.2 fun j =>
    aux_sym_2281.IntegralMatrixNs.aux_sym_5420 (((differentiable_apply 0).const_add 1).differentiableOn.mul ((h j).comp aux_sym_4070.differentiableOn fun _ => id)) U
  have mp := ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp 0 aux_sym_5420.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun v => ⟨v, LinearMap.congr_fun hL v⟩)
  refine mem_closure_iff_frequently.1 (aux_sym_10665.AuxNs317.aux_ne_zero_lem_375 P0 _) (mp ▸ Filter.eventually_map.2 ?_)
  filter_upwards [U, ContinuousAt.eventually_ne (g := fun v : Fin (e + 1) → ℂ => 1 + v 0) (y := 0)
    (continuous_const.add (continuous_apply 0)).continuousAt (by simp)] with v v1 v2
  exact not_not.2 ((congrArg (eval · P) (LinearMap.toMatrix'_mulVec L _).symm).trans (aux_sym_918 _ v2 _ v1))
theorem aux_eq_lem_7240 : D.aux_sym_5355 ⊤ D.y₀ = aux_decl_190 D := by rw [AuxStruct54.aux_sym_5355, (eq_top_iff.2 fun _ _ => aux_lem_29828 : aux_sym_4713 ⊤ = ⊤), top_inf_eq]; rfl

theorem aux_sym_7285 (aux_sym_10261 : auxDef_369) (con : AuxStruct23.auxDef_7877) (it : AuxStruct23.AuxNs2474) (aux_sym_3955 : AuxStruct23.complexDerivDistDef_18) (ib : Z.mvpolyPolyIdealDef_3) (aux_sym_10256 : F.aux_sym_3740) {M w k : ℕ} (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M)
    {Λ : Subgroup (aux_sym_5527 D.n)} (aux_sym_4494 : aux_sym_929 D M Λ) (aux_sym_6643 : 0 < w) [Fintype κ] {z : aux_sym_3583 D.n ℝ → κ → ℂ} (hz : ∀ i, aux_sym_4509 D Λ 1 w (z · i))
    (aux_sym_2926 : ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) {f : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_4509 D Λ 1 (w * k) f) :
    (∃ I : Fin (aux_decl_190 D + 1) → κ, AuxNs292 D.X fun y => z y ∘ I) ∧ Int D.X Set.univ k f z := by
  simp only [aux_iff_lem_1079] at hz hf
  obtain ⟨r, θ, 𝒯, B⟩ := aux_sym_10261 D M m0 aux_sym_9946
  obtain ⟨a, a0, aux_sym_4002⟩ := B.full
  obtain ⟨T, t1, t2⟩ := B.model.aux_sym_4076 _ aux_sym_4150
  obtain ⟨j₀, aux_sym_9222⟩ := Function.ne_iff.1 (B.model.ne _ aux_sym_4150)
  have N : D.aux_sym_5787 ⊤ D.y₀ := ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  let S := aux_decl_458 (Sum.elim (Sum.elim (fun _ => a) fun _ : Unit => w * k) fun _ => w)
    (fun y => Sum.elim (Sum.elim (θ y) fun _ => f y) (z y)) D.X
  let ι : Fin r → (Fin r ⊕ Unit) ⊕ κ := fun j => .inl (.inl j)
  have p : (vanishingIdeal ℂ S).IsPrime := AuxStruct23.aux_decl_50 _ (by
    rintro ((i | i) | i); exacts [(B.aux_sym_5811 i).1, hf.1.1, (hz i).1.1]) (aux_sym_4779 aux_sym_10256 D) ⟨_, aux_sym_4150⟩
  choose C hC using fun j => aux_sym_2926 a _ (mul_comm a w ▸ (aux_sym_4002 w fun y => θ y j ^ w).2 ⟨X j ^ w, by
    simpa using (isHomogeneous_X ℂ j).pow w, fun _ _ => by simp⟩)
  have aux_sym_5336 : ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → ∃ (s : ℂ), ∃ y ∈ D.X,
      x ∘ ι = s • θ y ∧ ∀ i, x (.inr i) ^ a = s ^ w * z y i ^ a := fun x x1 aux_sym_9368 => by
    simp only [map_mul, map_prod, eval_X] at aux_sym_9368
    choose s s0 y aux_sym_2778 y2 using fun β : κ → ℂ => con D M _ θ 𝒯 m0 aux_sym_9946 B a w Λ ⊤ D.y₀ (fun y => ∑ i, z y i ^ a * β i)
      (aux_sym_5526 _ fun i => (aux_sym_10006 D).mul_mem ((aux_sym_10006 D).pow_mem (hz i).1 a) ((aux_sym_10006 D).algebraMap_mem _)) ⟨a0, aux_sym_4002⟩ aux_sym_4494 (fun γ g y m => by
        simp only [(hz _).2 γ g y m, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]) N
      (fun o => eval x (Sum.elim (fun j => X (ι j)) (fun _ => ∑ i, X (.inr i) ^ a * MvPolynomial.C (β i)) o)) (fun F q =>
        (comp_aeval_apply _ (aeval x) F).symm.trans (x1 _ fun x' ⟨s, s0, y, m, e⟩ => (comp_aeval_apply _ (aeval x') F).trans
          (q _ ⟨s ^ a, pow_ne_zero _ s0, y, ⟨m, aux_lem_29828⟩, by
            rintro (j | j) <;> simp [e, ι, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]⟩)))
      (fun z => left_ne_zero_of_mul aux_sym_9368 (by simpa using congrFun z j₀)) ⟨T, t1, by simpa using right_ne_zero_of_mul aux_sym_9368⟩
    have e : ∀ β, x ∘ ι = s β • θ (y β) := fun β => funext fun j => by simpa using y2 β (.inl j)
    haveI : Countable (aux_sym_5527 D.n) := Function.Injective.countable (β := Fin D.n → Fin D.n → ℤ) (Units.val_injective (α := aux_sym_5046 D.n ℤ))
    obtain ⟨⟨γ, β⟩, q⟩ := aux_sym_5928 (ι := {γ : aux_sym_5527 D.n // ∃ β, y β = aux_sym_47 γ (y 0)}) (fun γ i => x (.inr i) ^ a -
        s γ.2.choose ^ w * z (y γ.2.choose) i ^ a) fun β => by
      obtain ⟨γ, -, g⟩ := (B.sep _ (aux_sym_2778 0).1 _ (aux_sym_2778 β).1).1 ⟨(s β)⁻¹ * s 0, mul_ne_zero (inv_ne_zero (s0 β)) (s0 0), by
        rw [mul_smul, ← e, e β, inv_smul_smul₀ (s0 β)]⟩
      refine ⟨⟨γ, β, g⟩, ?_⟩
      have u := (Exists.choose_spec (⟨β, g⟩ : ∃ β, y β = aux_sym_47 γ (y 0))).trans g.symm
      generalize Exists.choose _ = β' at u ⊢
      have v := y2 β (.inr ())
      rw [u, smul_left_injective ℂ (B.model.ne _ (aux_sym_2778 β).1) (show s β' • θ (y β) = s β • θ (y β) by rw [← e, ← u, ← e])]
      simpa [dotProduct, sub_mul, Finset.mul_sum, mul_assoc, sub_eq_zero] using v
    exact ⟨_, _, (aux_sym_2778 _).1, e _, fun i => sub_eq_zero.1 (congrFun q i)⟩
  have aux_sym_5555 : ∀ B : ℝ, ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → (∀ i, ‖x (.inr i)‖ ≤ B) →
      ‖x ∘ ι‖ ≤ 1 + ‖C‖ * |B| ^ a := fun B x x1 aux_sym_9368 aux_sym_9616 => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    obtain ⟨s, y, m, e, e'⟩ := aux_sym_5336 x x1 aux_sym_9368
    obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) a0
    have u : ‖ρ • z y‖ ≤ |B| := (pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i => le_trans (le_of_pow_le_pow_left₀ a0.ne'
      (norm_nonneg _) (by rw [← norm_pow, ← norm_pow, e', ← q, ← mul_pow]; rfl)) ((aux_sym_9616 i).trans (le_abs_self B))
    have v : ‖(x ∘ ι) j‖ ^ w ≤ ‖C‖ * |B| ^ a := by
      rw [e, Pi.smul_apply, ← norm_pow, smul_eq_mul, mul_pow, ← q, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hC j y m) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, ← norm_smul]
      exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm C j)) (pow_le_pow_left₀ (norm_nonneg _) u a) (by positivity) (norm_nonneg _)
    exact (le_total _ 1).elim (fun l => l.trans (le_add_of_nonneg_right (by positivity)))
      fun l => ((le_self_pow₀ l aux_sym_6643.ne').trans v).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R, r1, r2⟩ := it D M _ θ 𝒯 m0 aux_sym_9946 B a (w * k) Λ _ ((aux_sym_10006 D).pow_mem hf.1 a) ⟨a0, aux_sym_4002⟩ aux_sym_4494 fun γ g y m => by
    rw [Pi.pow_apply, hf.2 γ g y m, mul_pow, ← pow_mul, mul_comm a]; rfl
  choose Q aux_sym_1323 aux_sym_1492 using fun o => mvpoly_poly_mem_of_ideal_lem ib p (h := X (ι j₀) * ∏ i ∈ T, X (ι i)) (fun z => mul_ne_zero aux_sym_9222 t2 (by
      simpa [ι] using z _ ⟨1, one_ne_zero, _, aux_sym_4150, fun _ => rfl⟩)) Sum.inr o fun B => by
    rcases o with (j | j) | j
    · exact ⟨_, fun x x1 aux_sym_9368 aux_sym_9616 => (norm_le_pi_norm (x ∘ ι) j).trans (aux_sym_5555 B x x1 aux_sym_9368 aux_sym_9616)⟩
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin r → ℂ) (1 + ‖C‖ * |B| ^ a)).bddAbove_image (f := fun v =>
        (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval v (R.coeff i)‖) * ‖eval v 1‖) (Continuous.continuousOn
          ((continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => (continuous_eval _).norm))).mul
            (continuous_eval _).norm))
      refine ⟨K, fun x x1 aux_sym_9368 aux_sym_9616 => (aux_sym_638 r1 a0 ?_).trans (hK ⟨_, mem_closedBall_zero_iff.2 (aux_sym_5555 B x x1 aux_sym_9368 aux_sym_9616), rfl⟩)⟩
      rw [one_pow, Polynomial.scaleRoots_one, ← eval_X (f := x) (.inl (.inr j)), ← map_pow, ← of_complex_lem_270]
      refine x1 _ fun x' ⟨s, _, y, m, e⟩ => (of_complex_lem_270 ι x' R _).trans ?_
      rw [← r2 (s ^ a) y m, Polynomial.eval_map, show x' ∘ ι = s ^ a • θ y from funext fun j => e _, map_pow, eval_X, e, mul_pow,
        pow_right_comm]
      rfl
    · exact ⟨B, fun _ _ _ x => x j⟩
  refine ⟨by_contra fun n => ?_, hint (aux_sym_1323 (.inl (.inr ()))) fun y m l aux_sym_7933 => ?_⟩
  swap
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l aux_sym_6643
    have := (of_complex_lem_270 _ _ _ _).symm.trans (aux_sym_1492 (.inl (.inr ())) _ ⟨s, fun z => aux_sym_7933 (by rw [z, zero_pow aux_sym_6643.ne']), y, m, fun _ => rfl⟩)
    rw [eval_X] at this
    rw [← pow_mul]
    exact this
  have rk : AuxStruct23.aux_sym_9784 S (aux_decl_190 D) := AuxStruct23.aux_lem_13426 p Sum.inr (fun o => AuxStruct23.aux_lem_4247 _ _ (Q o) (aux_sym_1323 o) (by
      have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inr i))).toRingHom =
          (Ideal.Quotient.mk _).comp (rename Sum.inr).toRingHom := ringHom_ext
        (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
        fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
      rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact aux_sym_1492 o)) fun I => by_contra fun c => n ⟨I, fun j P g v => by_contra fun o => c ⟨P, o, fun x ⟨s, _, y, m, e⟩ => by
        rw [show (fun i => x (.inr (I i))) = s ^ w • z y ∘ I from funext fun i => e _, AuxStruct23.aux_eq_lem_10476 g, v y m, mul_zero]⟩⟩
  obtain ⟨ρ, Φ, aux_sym_9724, -, c1, c2, aux_sym_10146⟩ := aux_sym_3955 D M _ θ 𝒯 m0 aux_sym_9946 B ⊤ _ N
  obtain ⟨L, hL⟩ := aux_sym_8220 (F := fun v => θ (Φ v)) aux_sym_9724 (fun j => c2 _ (B.aux_sym_5811 j).1) (aux_sym_10146 1 one_ne_zero)
  obtain ⟨P, P0, aux_sym_918⟩ := (aux_eq_lem_7240.symm ▸ rk : AuxStruct23.aux_sym_9784 S (D.aux_sym_5355 ⊤ D.y₀)) fun i => ∑ j, MvPolynomial.C (L i j) * X (ι j)
  refine P0 (hL P fun l aux_sym_7933 v v1 => ?_)
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l a0
  refine Eq.trans ?_ ((comp_aeval_apply _ (aeval _) P).symm.trans (aux_sym_918 _ ⟨s, fun z => aux_sym_7933 (by
    rw [z, zero_pow a0.ne']), _, (c1 _ v1).1, fun _ => rfl⟩))
  refine congrArg (eval · P) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, ι, Sum.elim_inl]
  rfl
theorem of_subgroup_lem_5 {Γ : Subgroup (aux_sym_5527 D.n)} {Y M : ℕ} (L : AuxNs5727 D Γ Y) (m : 3 ∣ M) : aux_sym_929 D M (Γ ⊓ D.aux_sym_5807 M) := ⟨inf_le_right, ⟨by
  change Subgroup.relIndex _ _ ≠ 0
  rw [Subgroup.inf_relIndex_right]
  exact fun z => L.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.closure_mono fun _ h =>
    ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 m).trans (h.2 i j)⟩) z)⟩⟩
theorem of_subgroup_lem_18 {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {Y Y' : ℕ} (L : AuxNs5727 D Γ Y) (L' : AuxNs5727 D Γ' Y') : AuxNs5727 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem aux_sym_8063 {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {l k f} (h : aux_sym_4509 D Γ l k f) (m : Γ' ≤ Γ) : aux_sym_4509 D Γ' l k f := ⟨h.1, fun γ g => h.2 γ (m g)⟩
variable (aux_sym_10261 : auxDef_369) (con : AuxStruct23.auxDef_7877) (it : AuxStruct23.AuxNs2474) (aux_sym_3955 : AuxStruct23.complexDerivDistDef_18) (ib : Z.mvpolyPolyIdealDef_3) (aux_sym_10256 : F.aux_sym_3740)
include aux_sym_10261 con it aux_sym_3955 ib aux_sym_10256
theorem aux_lem_2024 : auxDef_7921 := fun D Γ Y w κ _ z _ L aux_sym_6643 hz aux_sym_2926 =>
  have k := fun Γ' Y' k f (L' : AuxNs5727 D Γ' Y') (h : aux_sym_4509 D Γ' 1 (w * k) f) => aux_sym_7285 aux_sym_10261 con it aux_sym_3955 ib aux_sym_10256 three_pos dvd_rfl
    (of_subgroup_lem_5 (of_subgroup_lem_18 L L') dvd_rfl) aux_sym_6643 (fun i => aux_sym_8063 (hz i) (inf_le_left.trans inf_le_left)) aux_sym_2926
      (aux_sym_8063 h (inf_le_left.trans inf_le_right))
  ⟨(k Γ Y 0 0 L complex_of_subgroup_lem).1, fun Γ' Y' j f L' h => (k Γ' Y' j f L' h).2⟩
theorem aux_sym_10909 (aux_sym_6612 : AuxStruct23.auxDef_13554) : matrixComplexNormDef_4 := fun D M w r z m0 aux_sym_9946 aux_sym_6643 hz aux_sym_2926 => by
  haveI : Nonempty D.X := ⟨⟨_, aux_sym_4150⟩⟩
  obtain ⟨m, η, C, C0, h1, h2, h3⟩ := aux_sym_10665.AuxNs317.mvpoly_submodule_eq_zero_lem r fun i (y : D.X) => z y i
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  have e : ∀ y : D.X, (fun i => η i y) = of A *ᵥ z y := fun y => funext fun i => by rw [← hA, Finset.sum_apply]; rfl
  have s : ∀ i, aux_sym_4509 D (D.aux_sym_5807 M) 1 w fun y => (of A *ᵥ z y) i := fun i => aux_iff_lem_1079.2 ⟨aux_sym_5526 Finset.univ fun j =>
    (aux_sym_10006 D).smul_mem (hz j).1 (A i j), fun γ q y m => by
      beta_reduce
      rw [show z (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • z y from funext fun j => (hz j).2 γ q y m, mulVec_smul]; rfl⟩
  have i : AuxNs292 D.X fun y => of A *ᵥ z y := fun j P p v => h3 j P p (funext fun y => by rw [aux_sym_10665.AuxNs317.aeval_eval_eq_of_mvpoly_lem_33, e, v y y.2]; rfl)
  have k := fun Γ Y k f (L : AuxNs5727 D Γ Y) (h : aux_sym_4509 D Γ 1 (w * k) f) => aux_sym_7285 aux_sym_10261 con it aux_sym_3955 ib aux_sym_10256 m0 aux_sym_9946 (of_subgroup_lem_5 L aux_sym_9946) aux_sym_6643
    (fun i => aux_sym_8063 (s i) inf_le_right) (fun k f h => (aux_sym_2926 k f h).elim fun K q => ⟨|K| * C ^ k, fun y a => (q y a).trans (by
      rw [mul_assoc, ← mul_pow, ← e ⟨y, a⟩]
      exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _) (h2 ⟨y, a⟩) k) (by positivity) (abs_nonneg K))⟩)
    (aux_sym_8063 h inf_le_left)
  have L : AuxNs5727 D (D.aux_sym_5807 3) 1 := ⟨le_rfl, by simp⟩
  obtain ⟨⟨I, hI⟩, -⟩ := k _ _ 0 0 L complex_of_subgroup_lem
  obtain rfl : m = aux_decl_190 D + 1 := le_antisymm (le_of_not_gt fun l => by
    obtain ⟨R, aux_sym_7579, aux_sym_6736⟩ := (aux_eq_lem_7240 ▸ aux_sym_2902.AuxNs2664.aux_sym_9269 aux_sym_10261 aux_sym_6612 it (aux_sym_4779 aux_sym_10256 D) m0 aux_sym_9946 (of_subgroup_lem_5 L aux_sym_9946) aux_sym_6643 (b := fun _ => 1) fun i =>
      aux_iff_lem_1079.1 (aux_sym_8063 ((mul_one w).symm ▸ s i) inf_le_right)) fun j => X (Fin.castLE l j)
    exact aux_sym_7579 (rename_injective _ (Fin.castLE_injective l) ((aux_sym_5019 i fun y a t t0 => (eval_rename _ _ _).trans (Eq.trans
      (congrArg (eval · R) (funext fun j => by simp)) ((comp_aeval_apply _ (aeval _) R).symm.trans (aux_sym_6736 _ ⟨t, t0, y, a, fun j => rfl⟩)))).trans
      (map_zero _).symm))) (by
    simpa using Fintype.card_le_of_injective I fun a b q => X_injective (sub_eq_zero.1 (hI 1 _ ((isHomogeneous_X ℂ a).sub
      (isHomogeneous_X ℂ b)) fun y _ => by simp [q])))
  exact ⟨of A, i, fun Γ Y j f L h => (k Γ Y j f L h).2⟩
end aux_sym_6671.aux_sym_6529.AuxNs5161
