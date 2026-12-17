import Proofs.MvPolynomial.MvpolyMatrixLinearMap12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W W.AuxNs3346 A Filter Topology

variable {D : AuxStruct54} {M w r Δ Y : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {y : aux_sym_3583 D.n ℝ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ}
  {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : aux_sym_3583 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem aux_decl_33 (E : AuxNs79 D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ aux_decl_190 D, ∃ x : aux_sym_3583 D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.AuxStruct153 M k (x · i)) ∧ ∀ f, D.AuxStruct153 M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, aux_sym_5952⟩, h1⟩ := complex_sum_ne_zero_of_lin_indep_lem (fun (y : D.X) (f : {f // D.AuxStruct153 M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J aux_sym_5952 ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : AuxStruct245 D β cd) (E : AuxNs79 D M w z Δ)
include c E
theorem AuxStruct245.aux_decl_173 [Fintype σ] (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (pr : aux_sym_10278.compactDef_4) (sd : complexDerivDef_6) (S : aux_sym_9860 M w z wt u ι) (hd : AuxNs6552 D.X wt u (aux_decl_190 D) Y)
    (aux_sym_6643 : ∀ o, 0 < wt o) {lam : ℂ} (aux_sym_7933 : lam ≠ 0) (G : (Fin (aux_decl_190 D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (aux_decl_190 D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (aux_decl_190 D + 1) ^ aux_decl_190 D * (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D * (w * (aux_decl_190 D + 1) + 1)) * wt o < N)
    (hm : w * (aux_decl_190 D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (aux_decl_190 D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ aux_decl_190 D * (w * (aux_decl_190 D + 1) + 2) ∧ ∀ A : Fin (aux_decl_190 D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ aux_sym_1100 D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = aux_sym_10768 z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, aux_sym_6438⟩ := c.aux_ne_zero_lem_393 E pr sd hy
  have h0 := mem_of_subalgebra_complex_lem E E.pos.2.1 S a1
  let g : (Fin (aux_decl_190 D + 1) × Fin r → ℂ) → Option (Fin (aux_decl_190 D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (aux_sym_10768 z a.curry y 0) * aux_decl_292 ι (a.curry j) - C (aux_sym_10768 z a.curry y j) * aux_decl_292 ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (aux_sym_8840 (w * (aux_decl_190 D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.aux_decl_292 _).C_mul _).sub ((S.aux_decl_292 _).C_mul _)]
  have hk : ∀ o : Option (Fin (aux_decl_190 D + 1)), aux_sym_8840 (w * (aux_decl_190 D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have aux_sym_2211 := fun (j : Fin (aux_decl_190 D + 1)) (x : Fin r → ℂ) => of_complex_lem_533 (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.aux_decl_78 E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (aux_decl_190 D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.aux_sym_8914 bs aux_sym_9054 E S (S.aux_decl_292 (A 0)) (by simpa only [eval_eq_lem_35, S.eq] using a3) v1
      (by rw [eval_eq_lem_35, v3]; exact one_ne_zero)
    have aux_sym_5719 : ∀ j, l * aux_sym_10768 z A x j = (Fin.cons 1 0 : Fin (aux_decl_190 D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have aux_sym_3314 := mul_ne_zero_iff.1 ((aux_sym_5719 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ aux_sym_3314.1) ?_ ((AuxNs6544.aux_sym_226 (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero aux_sym_7933 (pow_ne_zero _ (aux_sym_6438 x hx (fun j =>
      (mul_eq_zero.1 (aux_sym_5719 j.succ)).resolve_left aux_sym_3314.1) aux_sym_3314.2)))
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_10587 hd g _ hg (w * (aux_decl_190 D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (aux_decl_190 D + 1) → Fin r, C (aux_decl_357 D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (aux_decl_190 D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.sum_prod_of_complex_lem_2 (fun i => (E.aux_sym_4243 i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((aux_sym_2211 0 (z y)).mul (aux_sym_2211 j (z x))).sub ((aux_sym_2211 j (z y)).mul (aux_sym_2211 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, eval_eq_lem_35, S.eq, mul_comm]⟩) N hk A.uncurry (aux_sym_6291 _ _ N (fun o => by
    obtain ⟨n', aux_sym_6544, H', h4, h5, -⟩ := c.aux_decl_78 E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := aux_sym_209 (Ideal.span (Set.range fun p => aux_sym_3475 D.X wt u (g A.uncurry p))) h1 (option_aeval_eq_zero_of_mvpoly_lem _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show aux_sym_3475 D.X wt u (C (aux_sym_10768 z A y 0) * aux_decl_292 ι (A j.succ) - C (aux_sym_10768 z A y j.succ) * aux_decl_292 ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.aux_sym_9569 (aux_sym_6643 o) _ _ (option_aeval_eq_zero_of_mvpoly_lem _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul aux_sym_6544 (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => aux_sym_1323 (by rw [e, map_zero]), aux_sym_1492, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, aux_sym_8407, aux_sym_6691⟩ := comp (hg _) h4 hk (aux_sym_4257 _ hB _ h4)
  have h5 := eval_eq_zero_of_mvpoly_complex_lem_24 (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (aux_sym_8407 p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, aux_sym_6691 x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * aux_decl_292 ι (B _) - C _ * aux_decl_292 ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_eq_lem_35, eval_eq_lem_35, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem AuxStruct245.aux_sym_3038 {A : Fin (aux_decl_190 D + 1) → Fin r → ℂ} (h : aux_sym_929 z A) (hy : y ∈ D.X) : aux_sym_10768 z A y ≠ 0 := by
  refine fun e => aux_sym_1398 E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.aux_decl_78 E (aux_sym_8929 E) (aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 (aux_sym_8929 E).aux_sym_4243 le_rfl)
    (mem_of_subalgebra_complex_lem E E.pos.2.1 (aux_sym_8929 E) h) ((aux_sym_8929 E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.aux_sym_9569 one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def aux_decl_452 {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem AuxStruct245.aux_decl_68 (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (pr : aux_sym_10278.compactDef_4) (sd : complexDerivDef_6) {lam : ℂ} (aux_sym_7933 : lam ≠ 0) (aux_sym_2778 : Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ Y)
    (y2 : w * (aux_decl_190 D + 1) + 1 ≤ Y) (h_step_28263 : r ≤ Y) (aux_sym_9215 : Δ * M ^ D.n ^ 2 * (w * (w * (aux_decl_190 D + 1) + 1) + 1) ^ aux_decl_190 D ≤ Y)
    (Ξ : Finset (aux_sym_3583 D.n ℝ)) (h_step_53136 : ↑Ξ ⊆ D.X) : ∃ A : Fin (aux_decl_190 D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * aux_decl_452 (aux_decl_190 D) Y) ∧
      aux_sym_929 z (fun j i => A j i) ∧ ∃ n ≤ Y * (aux_decl_190 D + 1) ^ aux_decl_190 D, ∃ H, aux_sym_5412 (w * (aux_decl_190 D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (aux_sym_8840 (w * (aux_decl_190 D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * aux_decl_357 D β (aux_sym_10768 z fun j i => A j i) y ^ w) (aux_sym_10768 z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (aux_sym_10768 z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, aux_sym_9368⟩ := aux_decl_33 E (w * (w * (aux_decl_190 D + 1) + 1))
  have S : aux_sym_9860 M w z (Sum.elim 1 fun _ => w * (aux_decl_190 D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(aux_sym_8929 E).aux_sym_4243 _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := aux_sym_377 E E.pos.2.1 E.pos.2.2.2.1 S.aux_sym_4243 aux_sym_2778
  choose a ha using fun A => aux_sym_9368 _ (of_complex_lem_757 lam (aux_sym_7250 (of_complex_lem_468 pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (aux_decl_190 D + 1) + 1) (aux_decl_292 (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (aux_decl_190 D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (aux_decl_292 .inr (a A)) = lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (eval_eq_lem_35 _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (aux_decl_190 D + 1) ^ aux_decl_190 D = n₀
  have e1 : aux_decl_452 (aux_decl_190 D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ aux_decl_190 D * (Y + 1) := by rw [← hn]; rfl
  have aux_sym_3415 : 0 < Y := by omega
  choose! q q0 aux_sym_1323 aux_sym_1492 using fun y hy => c.aux_decl_173 E bs aux_sym_9054 pr sd S hd (fun o => by cases o <;> simp) aux_sym_7933 _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) aux_sym_3415
      simpa using add_le_add h_step_28263 (Nat.mul_le_mul (r1.trans aux_sym_9215) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.aux_exists_lem_507 E
  obtain ⟨p, p0, p1, p2⟩ := c.mvpoly_complex_ne_zero_lem_19 E aux_sym_2778 h0
  obtain ⟨A, a1, a2⟩ := aux_sym_7090 _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (h_step_53136 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have aux_sym_4494 := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.aux_decl_78 E S hd (mem_of_subalgebra_complex_lem E E.pos.2.1 S aux_sym_4494) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), aux_sym_4494, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (aux_sym_1323 y (h_step_53136 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (h_step_28263.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ aux_sym_3415)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := h_step_53136 (Finset.mem_coe.2 hy)
    have aux_sym_5719 : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = aux_sym_10768 z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := aux_sym_1492 y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 aux_sym_5719 v2
    have h5 := c.aux_sym_3038 E aux_sym_4494 hy'
    exact h5 (funext fun j => (aux_sym_5719 j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def aux_sym_7089 (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * aux_sym_9087 e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * aux_decl_452 e Y * Y) + B)) +
  (L + 2 * aux_decl_452 e Y * Y) + Y * (e + 1) ^ e * Y
theorem AuxStruct245.aux_sym_7565 (bs : auxDef_369) (aux_sym_9054 : mvpolyIdealComplexDef_3) (pr : aux_sym_10278.compactDef_4) (sd : complexDerivDef_6) (aux_sym_5928 : auxDef_10081) {lam : ℂ} {Q : ℕ} {B : ℝ} (aux_sym_9577 : 0 ≤ B)
    (hL : aux_sym_2064 D M w z β lam Q B) (aux_sym_2778 : Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ Y) (y2 : w * (aux_decl_190 D + 1) + 1 ≤ Y) (h_step_28263 : r ≤ Y)
    (aux_sym_9215 : Δ * M ^ D.n ^ 2 * (w * (w * (aux_decl_190 D + 1) + 1) + 1) ^ aux_decl_190 D ≤ Y) (hQ : Y * (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D * Y) ≤ Q)
    (Ξ : Finset (aux_sym_3583 D.n ℝ)) (h_step_53136 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : aux_sym_7089 (aux_decl_190 D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, AuxStruct121 D z Ξ B' s 𝔇 ∧ (∃ h, aux_sym_9497 D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ aux_sym_1830 B' d ∧
      AuxNs188 D.X B' (w * (aux_decl_190 D + 1) + 1) (fun y => d * (lam * aux_decl_357 D β s y ^ w)) s := by
  classical
  obtain ⟨-, aux_sym_7933, S, s1, s2⟩ := hL
  obtain ⟨A, a1, aux_sym_4494, n, n1, H, h1, h2, h3⟩ := c.aux_decl_68 E bs aux_sym_9054 pr sd aux_sym_7933 aux_sym_2778 y2 h_step_28263 aux_sym_9215 (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset aux_sym_10665.P.aux_sym_4150 h_step_53136)
  have aux_sym_6643 := E.pos.2.2.2.1
  have h_step_25286 : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have aux_sym_6754 : (1 : ℝ) ≤ Y := by exact_mod_cast aux_sym_6643.trans_le h_step_25286
  have h_step_43083 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [aux_sym_7089, show aux_decl_452 (aux_decl_190 D) (Y : ℝ) = (aux_decl_452 (aux_decl_190 D) Y : ℕ) by simp [aux_decl_452], show (Y : ℝ) * (aux_decl_190 D + 1) ^ aux_decl_190 D =
    (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) by simp] at hB
  generalize aux_decl_452 (aux_decl_190 D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have aux_sym_8407 : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ h_step_28263
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize aux_sym_4104 : (Y : ℝ) * ((aux_decl_190 D + 1) * B₁ + B) = B₂ at hB
  have aux_sym_6691 : B₁ + B ≤ B₂ := by
    have : 0 ≤ aux_decl_190 D * B₁ := by positivity
    rw [← aux_sym_4104]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) aux_sym_6754)
  set s := aux_sym_10768 z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.AuxStruct153 M w (s · j) := of_complex_lem_505 E _
  have aux_sym_7538 : D.AuxStruct153 M (w * (aux_decl_190 D + 1) + 1) (aux_decl_357 D β s) := of_complex_lem_468 pr E c.bs _
  have aux_sym_6904 := of_complex_lem_757 lam (aux_sym_7250 aux_sym_7538 w)
  have aux_sym_10448 : ∀ k a, D.AuxStruct153 M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, aux_sym_1830 B (l * z y i)) → (∀ J, aux_sym_1830 B (l ^ (w * (aux_decl_190 D + 1) + 1) *
      (lam * aux_decl_357 D β (fun x => z x ∘ J) y ^ w))) → aux_sym_1830 B₂ (l ^ k * a y)) → aux_sym_10453 D.X (aux_sym_8840 k) (fun y o => o.elim (a y) (s y)) (aux_decl_190 D) Y
        (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D * Y) B₂ := fun k a ha h => by
    refine c.aux_sym_10448 E E.pos.2.1 aux_sym_6643 (fun o => ?_) s1 ((Nat.mul_le_mul_right _ h_step_25286).trans hQ) (fun y hy => ?_) aux_sym_2778
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l aux_sym_1247 aux_sym_2187
      | some j =>
        have := aux_sym_3091.mono (aux_sym_3091.aux_sym_378 Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => aux_sym_1247 i) (a2 j)) aux_sym_6691
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := aux_sym_2668 (aux_sym_10448 _ _ aux_sym_6904 fun y hy l _ aux_sym_2187 => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (aux_decl_190 D + 1) + 1) * lam) aux_sym_6643
    have := aux_sym_3091.pow (aux_sym_3091.aux_sym_378 (B' := (aux_decl_190 D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (aux_decl_190 D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * aux_decl_357 D β (fun x => z x ∘ J) y) (fun J _ => aux_lem_31490 aux_sym_6643 aux_sym_9577 (by rw [mul_pow, hζ, mul_assoc]; exact aux_sym_2187 J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.sum_prod_of_complex_lem_2 (fun i => (E.aux_sym_4243 i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine aux_sym_3091.mono (by simpa [mul_left_comm] using this) ?_
    rw [← aux_sym_4104]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ aux_sym_1830 (aux_sym_9087 (aux_decl_190 D) (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) Y B₂) d ∧
      AuxNs188 D.X (aux_sym_9087 (aux_decl_190 D) (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', aux_sym_6544, H', h4, -, h5, -⟩ := c.aux_decl_78 E (aux_sym_8929 E) (aux_sym_377 E E.pos.2.1 aux_sym_6643 (aux_sym_8929 E).aux_sym_4243 aux_sym_2778) (mem_of_subalgebra_complex_lem E E.pos.2.1 (aux_sym_8929 E) aux_sym_4494)
      ((aux_sym_8929 E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := aux_sym_2668 (aux_sym_10448 1 _ ((aux_sym_8929 E).aux_sym_4243 i) fun y _ l aux_sym_1247 _ => aux_sym_3091.mono (by simpa using aux_sym_1247 i) (by linarith))
      (by linarith) h4 aux_sym_6544 (aux_sym_6643.trans_le h_step_25286) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have aux_sym_6544 : ((n * (w * (aux_decl_190 D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have aux_sym_5404 : 0 ≤ aux_sym_9087 (aux_decl_190 D) (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [aux_sym_9087]; positivity
  generalize aux_sym_9087 (aux_decl_190 D) (Y * (aux_decl_190 D + 1) ^ aux_decl_190 D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 aux_sym_5404
  have aux_sym_1186 := (Nat.cast_nonneg _).trans aux_sym_6544
  have aux_sym_7089 : 0 ≤ Y * B₄ := by positivity
  have aux_sym_9222 : ∀ U : Finset (Fin r), aux_sym_1830 (Y * B₄) (∏ i ∈ U, t i) := fun U => aux_sym_3091.mono (aux_sym_3091.aux_decl_100 U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using h_step_28263))) aux_sym_5404)
  have aux_sym_8421 : ∀ i, AuxNs188 D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact aux_lem_33095 (of_complex_lem_274 (t2 i) (aux_sym_9222 _)) (by linarith)
  have aux_sym_9739 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, complex_coeff_eq_of_mvpoly_lem_2, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have aux_sym_7125 := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, aux_sym_9739, aux_sym_3091.mono (aux_sym_9222 _) (by linarith), aux_sym_8421⟩,
    by rw [aux_sym_7125]; exact aux_sym_6544.trans (by linarith), aux_sym_7125.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, aux_sym_3091.mono d1 (by linarith), aux_lem_33095 d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact aux_sym_3091.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.AuxNs334 aux_sym_5928 E fs (by omega) aux_sym_6904 (c.sum_of_complex_lem_10 E _ lam) (fun y _ h => by simp [h, aux_sym_6643.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((AuxNs6544.aux_sym_226 (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := aux_sym_8421 i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 aux_sym_9739), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_6643.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, aux_lem_6664 (of_complex_lem_757 (-d * lam) (aux_sym_7250 aux_sym_7538 w)) (sum_of_finset_lem_4 (k := (w + 1) * (n * ((w + 1) * (aux_decl_190 D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * aux_decl_357 D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert aux_lem_6664 (eval_of_mvpoly_complex_lem (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (aux_sym_7250 aux_sym_6904 i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [aux_sym_7125, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def aux_sym_6666 {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem aux_le_lem_1693 {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : aux_decl_190 D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ aux_decl_190 D ≤ aux_sym_6666 n Δ ∧ w * (aux_decl_190 D + 1) + 1 ≤ aux_sym_6666 n Δ ∧
    r ≤ aux_sym_6666 n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (aux_decl_190 D + 1) + 1) + 1) ^ aux_decl_190 D ≤ aux_sym_6666 n Δ := by
  have h1 : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, aux_sym_6643, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (aux_decl_190 D + 1) + 1) + 1) ^ aux_decl_190 D ≤ aux_sym_6666 n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ aux_sym_6666 n Δ := Nat.le_add_left _ _
  have aux_sym_10106 : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem aux_sym_7565 : auxDef_3726 := by
  intro bs aux_sym_2103 pr aux_sym_9054 aux_sym_5928 sd n
  obtain ⟨k, hk⟩ := aux_sym_4795 (P := fun e c => (∀ x : ℝ, x ≥ 0 → |aux_sym_6666 n x * (aux_sym_6666 n x * (e + 1) ^ e * aux_sym_6666 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |aux_sym_7089 e (aux_sym_6666 n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show aux_sym_360 _ from ?_) (show aux_sym_360 _ from ?_) <;> simp only [aux_sym_7089, aux_sym_9087, aux_decl_452, aux_sym_6666] <;>
      with_reducible_and_instances repeat' first | exact aux_sym_360.aux_decl_6 | exact aux_sym_360.const _ | apply aux_sym_360.add | apply aux_sym_360.mul | apply aux_sym_360.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B aux_sym_9577 hL Ξ h_step_53136 => ?_⟩
  obtain ⟨cd, c⟩ := ex aux_sym_2103 hL.1
  obtain ⟨aux_sym_3129, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := aux_le_lem_1693 E hn hM
  have e1 : ((aux_sym_6666 n Δ : ℕ) : ℝ) = aux_sym_6666 n (Δ : ℝ) := by simp [aux_sym_6666]
  have h_step_43083 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.aux_sym_7565 E bs aux_sym_9054 pr sd aux_sym_5928 aux_sym_9577 hL aux_sym_2778 y2 h_step_28263 aux_sym_9215 ?_ Ξ h_step_53136 (le_trans ?_ ((le_abs_self _).trans ((hk _ aux_sym_3129).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ aux_sym_3129).1 _ aux_sym_1531)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : aux_sym_6666 n (Δ : ℝ) ≤ aux_sym_6666 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [aux_sym_6666]
      gcongr <;> linarith
    have h2 : 0 ≤ aux_sym_6666 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize aux_sym_6666 n (Δ : ℝ) = a, aux_sym_6666 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [aux_sym_7089, aux_sym_9087, aux_decl_452]
    gcongr <;> linarith

end aux_sym_6671.aux_sym_7188.K
