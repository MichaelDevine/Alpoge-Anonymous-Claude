import Proofs.MvPolynomial.MvpolyMatrixLinearMapExists
import Proofs.MvPolynomial.MvpolyPolyMatrixEq84

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W W.AuxNs3346 A Filter Topology

variable {D : AuxStruct54} {M w r Δ Y : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : aux_sym_3583 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (aux_decl_190 D + 1) → Fin r → ℂ}
def aux_decl_292 (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev aux_sym_10768 (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ) (x : aux_sym_3583 D.n ℝ) (j : Fin (aux_decl_190 D + 1)) : ℂ := ∑ i, A j i * z x i
def aux_sym_929 (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (aux_sym_10768 z A)
theorem eval_eq_lem_35 (a : Fin r → ℂ) (v : σ → ℂ) : eval v (aux_decl_292 ι a) = ∑ i, a i * v (ι i) := by
  simp [aux_decl_292]
theorem of_complex_lem_533 (ι : Fin r → σ) (a : Fin r → ℂ) : (aux_decl_292 ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem aux_sym_9860.x (S : aux_sym_9860 M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem aux_sym_9860.aux_decl_292 (S : aux_sym_9860 M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (aux_decl_292 ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem aux_sym_8929 (E : AuxNs79 D M w z Δ) : aux_sym_9860 M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.aux_sym_4243 i, fun _ => rfl, fun _ _ => rfl⟩
theorem of_complex_lem_505 (E : AuxNs79 D M w z Δ) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ) (j : Fin (aux_decl_190 D + 1)) : D.AuxStruct153 M w (aux_sym_10768 z A · j) := by
  exact sum_of_finset_lem_4 _ fun i _ => of_complex_lem_757 _ (E.aux_sym_4243 i)
theorem of_complex_lem_468 (pr : aux_sym_10278.compactDef_4) (E : AuxNs79 D M w z Δ) (hβ : AuxStruct50 D β) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ) :
    D.AuxStruct153 M (w * (aux_decl_190 D + 1) + 1) (aux_decl_357 D β (aux_sym_10768 z A)) := by
  exact (pr D M w _ (aux_sym_10768 z A) β id E.pos.2.1 E.pos.2.2.1 (of_complex_lem_505 E A) hβ).1
theorem mem_of_subalgebra_complex_lem {M' : ℕ} (E : AuxNs79 D M w z Δ) (M0 : 0 < M') (S : aux_sym_9860 M' w z wt u ι) (h : aux_sym_929 z A) (T : Subalgebra ℂ (aux_sym_7723 D.X wt u))
    (hT : aux_sym_995 T) (hs : ∀ j, aux_sym_3475 D.X wt u (aux_decl_292 ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => aux_lem_29077 (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    aux_lem_29077 (a := 1) (k := 1) (fun j => S.aux_decl_292 (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.aux_sym_4243 o)
  · simpa only [eval_X, S.eq, eval_eq_lem_35] using h i
variable (c : AuxStruct245 D β cd) (E : AuxNs79 D M w z Δ)
include c E
theorem AuxStruct245.aux_decl_78 {M' : ℕ} (S : aux_sym_9860 M' w z wt u ι) (hd : AuxNs6552 D.X wt u (aux_decl_190 D) Y)
    (h : ∀ T, aux_sym_995 T → (∀ j, aux_sym_3475 D.X wt u (aux_decl_292 ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (aux_decl_190 D + 1) ^ aux_decl_190 D, ∃ H, aux_sym_5412 k n H ∧
      (∀ F, aux_sym_3475 D.X wt u (aeval (fun o : Option _ => o.elim f fun j => aux_decl_292 ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (aux_sym_8840 k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (aux_sym_10768 z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ aux_sym_1100 D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.aux_sym_94 S.aux_sym_4243
  obtain ⟨J, aux_sym_5952⟩ := E.aux_sym_8220 β c.bs _ aux_sym_10665.P.aux_sym_4150
  have hg : ∀ o : Option (Fin (aux_decl_190 D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => aux_decl_292 ι (A j)) (aux_sym_8840 k o) := fun o => by
    cases o
    exacts [hf, S.aux_decl_292 _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := aux_sym_7188.A.aux_decl_78 hd _ ((aux_iff_lem_877 fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.aux_sym_294 (fun j => (E.aux_sym_4243 (J j)).1.1) aux_sym_10665.P.aux_sym_4150 aux_sym_5952)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, eval_iff_of_mvpoly_complex_lem_4 (AuxNs6544.aux_lem_7 hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (aeval_eq_lem_122 _ _ F).symm)
    cases o <;> simp only [Option.elim, eval_eq_lem_35, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (eval_eq_lem_35 _ _).symm.trans (v2 (some j))⟩
theorem AuxStruct245.aux_sym_4494 (h : ∀ T, aux_sym_995 T → (∀ j, aux_sym_3475 D.X 1 z (aux_decl_292 id (A j)) ∈ T) → ∀ x, x ∈ T) : aux_sym_929 z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.aux_decl_78 E (aux_sym_8929 E) (aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 (aux_sym_8929 E).aux_sym_4243 le_rfl) h ((aux_sym_8929 E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem AuxStruct245.aux_exists_lem_507 : ∃ A, aux_sym_929 z A := by
  have := c.aux_sym_94 (aux_sym_8929 E).aux_sym_4243
  have e : ∀ (N : Fin (aux_decl_190 D + 1) → Fin r → ℤ) j, aux_sym_3475 D.X 1 z (aux_decl_292 id fun i => N j i) = aux_sym_4565 N (fun i => aux_sym_3475 D.X 1 z (X i)) j :=
    fun N j => by simp [aux_decl_292, aux_sym_4565]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (aux_decl_190 D + 1)) (fun i => aux_sym_3475 D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, aux_sym_1305, f1, -, f2⟩ := aux_decl_297 (aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 (aux_sym_8929 E).aux_sym_4243 le_rfl) 1
      (fun o => o.elim (X i) fun j => aux_decl_292 id fun i => N j i) fun o => by
        cases o
        exacts [(aux_sym_8929 E).x i, (aux_sym_8929 E).aux_decl_292 _]
    rw [show (fun o : Option (Fin (aux_decl_190 D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, aux_sym_1305, f1, by simpa only [e] using option_aeval_eq_zero_of_mvpoly_lem _ (of_complex_lem_267.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.aux_sym_4494 E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem AuxStruct245.mvpoly_complex_ne_zero_lem_19 (hY : Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ Y) (h : aux_sym_929 z A) : ∃ q : MvPolynomial (Fin (aux_decl_190 D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D) + 1 + 1) ^ aux_decl_190 D * 1 ∧
      ∀ A' : Fin (aux_decl_190 D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → aux_sym_929 z A' := by
  have := c.aux_sym_94 (aux_sym_8929 E).aux_sym_4243
  have hd := aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 (aux_sym_8929 E).aux_sym_4243 hY
  have h1 : ∀ i, aux_sym_3475 D.X 1 z (X i) ^ (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D) ∈ Ideal.span (Set.range fun j => aux_sym_3475 D.X 1 z (aux_decl_292 id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.aux_decl_78 E (aux_sym_8929 E) hd (mem_of_subalgebra_complex_lem E E.pos.2.1 (aux_sym_8929 E) h) ((aux_sym_8929 E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.aux_sym_9569 one_pos _ _ (option_aeval_eq_zero_of_mvpoly_lem _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (aux_decl_190 D + 1) ^ aux_decl_190 D = n at h1
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_10587 hd (fun a j => aux_decl_292 id (a.curry j)) (fun _ => 1) (fun _ _ => (aux_sym_8929 E).aux_decl_292 _) 1 (fun y _ j =>
    ⟨aux_decl_292 (Prod.mk j) (z y), (of_complex_lem_533 _ _).totalDegree_le, fun a => by simp [eval_eq_lem_35, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (aux_sym_6291 _ n _ h1 (by simp))
  exact ⟨q, aux_sym_1323, aux_sym_1492, fun A' h' => c.aux_sym_4494 E (aux_lem_20445 (g := fun j => aux_decl_292 id (A' j)) (fun _ => (aux_sym_8929 E).aux_decl_292 _) (r * n) (aux_sym_4257 A'.uncurry h'))⟩
theorem AuxStruct245.complex_exists_lem_8 (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (aux_decl_190 D) → Fin r → ℂ,
    aux_sym_929 z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.aux_sym_94 (aux_sym_8929 E).aux_sym_4243
  obtain ⟨A, hA⟩ := c.aux_exists_lem_507 E
  have h0 := mem_of_subalgebra_complex_lem E E.pos.2.1 (aux_sym_8929 E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.aux_decl_78 E (aux_sym_8929 E) (aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 (aux_sym_8929 E).aux_sym_4243 le_rfl) h0 ((aux_sym_8929 E).aux_decl_292 a)
  obtain ⟨p, -, hp⟩ := aux_sym_7090 _ (mul_ne_zero (X_ne_zero 0) (complex_coeff_ne_zero_of_mvpoly_lem
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (eval_iff_of_mvpoly_complex_lem_4 ((aux_sym_8929 E).aux_decl_292 a)).1 e y hy
      rw [eval_eq_lem_35] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, complex_coeff_eq_of_mvpoly_lem_2] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] aux_sym_7723 D.X 1 z := Fintype.linearCombination ℂ fun i => aux_sym_3475 D.X 1 z (X i)
  have hL : ∀ a, aux_sym_3475 D.X 1 z (aux_decl_292 id a) = L a := fun a => by simp [aux_decl_292, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show aux_sym_8840 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.aux_sym_4494 E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine aux_sym_62 h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have aux_sym_10106 := AuxNs6544.aux_lem_30646 (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      aux_sym_3475 D.X 1 z (o.elim (aux_decl_292 id a) fun j => aux_decl_292 id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at aux_sym_10106
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) aux_sym_10106
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => mem_of_subalgebra_complex_lem_3 T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem AuxStruct245.aux_ne_zero_lem_393 (pr : aux_sym_10278.compactDef_4) (sd : complexDerivDef_6) (hy : y ∈ D.X) : ∃ A, aux_sym_929 z A ∧ aux_sym_10768 z A y = Fin.cons 1 0 ∧ complexCompactNormDef M z 1 (aux_sym_10768 z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (aux_decl_190 D), aux_sym_10768 z A x j.succ = 0) → aux_sym_10768 z A x 0 ≠ 0 → aux_decl_357 D β (aux_sym_10768 z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ complexCompactNormDef M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.aux_sym_722 y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, aux_sym_5336, aux_sym_5555, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact aux_sym_3657 x hx
  have aux_sym_2648 := fun i => (E.aux_sym_4243 i).1.1
  let B : (Fin (aux_decl_190 D) → Fin r → ℂ) → Fin (aux_decl_190 D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : aux_sym_3583 D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (aux_decl_190 D)), aux_sym_10768 z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h_step_2587 : ∀ i, D.aux_sym_8435 (ζ · i) := fun i => (aux_decl_241 D).sub_mem (aux_sym_2648 i) ((aux_decl_241 D).mul_mem (of_complex_lem_505 E (B 0) 0).1.1 ((aux_decl_241 D).algebraMap_mem _))
  have h_step_10807 : ζ y = 0 := by simp [ζ, ha]
  have aux_sym_6806 : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (aux_decl_190 D), aux_sym_10768 z (B l) x j.succ = 0) → aux_sym_10768 z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (aux_sym_283 D β v)) (cd x) ξ = 0 → ξ = 0) → aux_decl_357 D β (aux_sym_10768 z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (complex_sum_iff_lem_2 _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.sum_eq_of_complex_lem_69 h_step_2587 _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.complex_deriv_eq_lem_13 h_step_2587 hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have aux_sym_5701 : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.complex_exists_lem_8 E hy a ha
  obtain ⟨q, aux_sym_1323, -, aux_sym_1492⟩ := c.mvpoly_complex_ne_zero_lem_19 E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, aux_decl_357 D β (aux_sym_10768 z (B l)) y ≠ 0 := by
    obtain ⟨J, aux_sym_5952⟩ := E.aux_sym_8220 β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (aux_sym_283 D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((complex_sum_iff_lem_2 _ _).1 aux_sym_5952 (-∑ i, aux_decl_266 D (β i) (aux_sym_10768 z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.complex_deriv_eq_lem_13 h_step_2587 hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, aux_decl_266 D (β i) (ζ · (J j)) y = aux_decl_266 D (β i) (z · (J j)) y - aux_decl_266 D (β i) (aux_sym_10768 z (B 0) · 0) y * z y (J j) := fun i =>
          (c.aux_sym_10975 (h_step_2587 _) hy i).unique ((c.aux_sym_10975 (aux_sym_2648 _) hy i).sub ((c.aux_sym_10975 (of_complex_lem_505 E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, aux_sym_6806 _ y hy (fun j => (e1 _ y j).trans (by simp [h_step_10807])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => aux_decl_357 D β (aux_sym_10768 z (B l)) y := by
    simp only [c.sum_prod_of_complex_lem_2 aux_sym_2648 _ hy]
    fun_prop
  obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := (sd _ _ _ (fun v => ζ (aux_sym_283 D β v)) c.op (differentiableOn_pi.2 fun i => c.aux_sym_5811.1 (h_step_2587 i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 aux_sym_1323 h1)
  refine ⟨B l, aux_sym_1492 _ aux_sym_1247, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [h_step_10807])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(of_complex_lem_468 pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.aux_sym_9256 E hγ).1 y hy))) aux_sym_2187
  · refine aux_sym_6806 l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end aux_sym_6671.aux_sym_7188.K
