import Proofs.Matrix.MatrixLinearMapSubmonoidEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915
open Matrix Complex Metric MeasureTheory aux_sym_6671 aux_sym_6671.aux_sym_3200 Filter
open W (aux_sym_11009 aux_sym_4831 aux_sym_995 aux_sym_2804)
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_10170 aux_sym_10769 aux_sym_8323 auxDef_144 aux_sym_10369 auxDef_4686 aux_sym_6047 measureDef)
open aux_sym_10665 (aux_decl_156 auxDef_10560 aux_sym_4497 aux_sym_364)
open aux_sym_10665.P (aux_sym_8370 aux_eq_lem_1843)
open aux_sym_6529.Std (aux_eq_lem_15528 AuxNs2214 aux_sym_6959 of_complex_lem_897)
open Real (exp_pos exp_le_exp)

theorem aux_lem_453 (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem exp_le_lem_93 {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem aux_lem_17028 {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (aux_lem_453 _).trans (aux_lem_453 _)⟩
theorem aux_sym_373 {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (exp_le_lem_93 h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := exp_le_lem_93 (h.trans (aux_lem_453 C))
  have h_step_43117 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have aux_sym_9616 : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have aux_sym_10280 : 64 ≤ E := by linarith
  have aux_sym_5432 : 0 < E := by linarith
  have aux_sym_7858 := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans h_step_43117).trans aux_sym_7858
  have aux_sym_3759 : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have aux_sym_9048 : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have aux_sym_9577 : 0 < B := by rw [hB]; positivity
  have h_step_31345 : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) aux_sym_5432.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans aux_sym_7858)
  have aux_sym_6202 := (aux_lem_453 E).trans aux_sym_7858
  replace aux_sym_9616 := aux_sym_9616.trans aux_sym_7858
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear h_step_43117 aux_sym_7858 hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have aux_sym_8336 : 4 ≤ V := by linarith
  have aux_sym_1489 : 0 < V := by linarith
  have aux_sym_5270 : (0 : ℝ) < k := (pow_pos aux_sym_1489 _).trans_le aux_sym_9048
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos aux_sym_1489 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt aux_sym_5270.le, mul_inv_cancel₀ aux_sym_5270.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right aux_sym_9048 (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le aux_sym_1489.le, aux_sym_9569 aux_sym_8336 s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_31345 t0.le) (pow_pos aux_sym_1489 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [aux_sym_9569 aux_sym_8336 s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (aux_sym_10280.trans aux_sym_6202) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : AuxStruct54} {gp : auxDef_144} {c k R : ℕ} {η : ℝ} {t : Fin 2 → aux_sym_5046 D.n ℝ}
theorem aux_lem_31953 (cn : auxDef_10560) (tr : aux_sym_10769) (gp : auxDef_144) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (H : aux_sym_6959 c η (aux_sym_8370 hy) y t) : aux_sym_6959 c η D y t :=
    fun k aux_sym_5653 Γ Ω ι _ s l f w => by
  have aux_sym_4936 := aux_eq_lem_1843 hy
  have h_step_37178 : aux_sym_11009 (aux_sym_8370 hy) = aux_sym_11009 D := by unfold aux_sym_11009 aux_sym_4497; rw [aux_sym_4936]; rfl
  have aux_sym_8653 : aux_sym_4831 (aux_sym_8370 hy) = aux_sym_4831 D := by unfold aux_sym_4831; rw [aux_sym_4936]
  have aux_sym_2158 : aux_sym_995 (aux_sym_8370 hy) = aux_sym_995 D := by unfold aux_sym_995; rw [aux_sym_4936]; rfl
  obtain ⟨-, -, -, aux_sym_6445, j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_3388⟩ := tr (aux_sym_8370 hy) D (1 : aux_sym_5046 D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, aux_sym_4936] at aux_sym_6445 aux_sym_725 aux_sym_3388
  have aux_sym_3336 : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (aux_sym_8370 hy)).2.2.2.2
    exact (b x (aux_sym_4936.ge m)).1.ne (by rw [← (aux_sym_725 x m).1, z]; simp)
  have aux_sym_10648 : ∀ (F F₁ : aux_sym_3583 D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → aux_sym_2804 D k F x = aux_sym_2804 (aux_sym_8370 hy) k F₁ x := fun F F₁ x m e => by
    rw [aux_sym_2804, aux_sym_2804, e, ← (aux_sym_725 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have aux_sym_5926 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (aux_sym_3336 x m), one_pow, mul_one]
  have h_step_656 := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have aux_sym_4775 : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.aux_sym_9256 (aux_sym_364 D γ) x * j x = j (aux_sym_47 γ x) * (aux_sym_8370 hy).aux_sym_9256 (aux_sym_364 D γ) x := fun γ m =>
    (aux_sym_3388 (L.aux_sym_7426 ℝ γ) (L.aux_sym_7426 ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (h_step_656 γ m)
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := H k aux_sym_5653 Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [aux_sym_8653, h_step_37178]; exact w.cls, by rw [h_step_37178]; exact w.den,
    by rw [aux_sym_8653, h_step_37178, aux_sym_2158]; exact fun h m o a p x q r => (w.aux_sym_5198 h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [h_step_37178, aux_sym_4936]; exact w.grp, by rw [aux_sym_2158]; exact w.fin, by
      rw [aux_sym_8653]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (aux_sym_3336 (aux_sym_47 γ.1 x)
        ((h_step_656 _ γ.2).2 x m.1))) ((aux_sym_5926 _ _ ((h_step_656 _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show aux_sym_364 (aux_sym_8370 hy) γ.1 = aux_sym_364 D γ.1 from rfl, ← aux_sym_4775 _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← aux_sym_5926 a x m.1],
    by rw [aux_sym_8653]; exact fun a => ⟨of_complex_lem_897 ((aux_sym_6445 _).1 (w.aux_sym_2926 a).1) aux_sym_4350.1 k, fun x m => (aux_sym_10648 _ _ x m.1 (aux_sym_5926 a x m.1)).ge.trans ((w.aux_sym_2926 a).2 x m)⟩⟩
  rw [aux_sym_4936] at aux_sym_8753
  rw [aux_sym_8653, aux_sym_2158] at aux_sym_10939
  refine ⟨fun x => u x * j x ^ k, (aux_sym_6445 _).2 (of_complex_lem_897 u1 aux_sym_7167.1 k), fun x m => ⟨(aux_sym_10648 _ _ x m rfl).trans_le (aux_sym_8753 x m).1, fun γ n => ?_⟩,
    fun a x m o => (aux_sym_10648 _ _ x m.1 ?_).trans_le (aux_sym_10939 a x m o)⟩
  · beta_reduce
    rw [(aux_sym_8753 x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show aux_sym_364 (aux_sym_8370 hy) γ = aux_sym_364 D γ from rfl, ← aux_sym_4775 γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← aux_sym_5926 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : aux_sym_5458 (AuxNs233 gp D) D.X e d} {μ : aux_sym_3583 D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = aux_sym_3129 D)
  (hq : ∀ x z, S.q x z = √(aux_decl_452 D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem aux_sym_6342 {ν : Seminorm ℝ (aux_sym_3583 D.n ℝ)} (hν : ∀ v, ν v ^ 2 = aux_sym_8639 D D.y₀ v) (h : aux_sym_10369 D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ aux_sym_4831 D (t i))
    (hl : ∀ f, D.aux_sym_8435 f → S.aux_sym_4292 fun x => f x) {r : ℝ} (aux_sym_6612 : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (aux_sym_5527 D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : AuxNs2214 c η D D.y₀ t k Γ Ω s l f) :
    S.aux_sym_1473 {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ aux_sym_4831 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have aux_sym_6666 : ∀ g : AuxNs233 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (aux_decl_371 g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((aux_sym_6666 _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b aux_sym_6198 aux_sym_6682 u hu v aux_sym_6589 fa fb x hx q => ?_, fun a => hl _ (w.aux_sym_2926 a).1⟩
  · obtain ⟨a, rfl, α, m, aux_sym_10146, aux_sym_10046⟩ := w.den g.1 g.2 (aux_sym_6666 g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : AuxNs233 gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, aux_sym_10146⟩
    have := mul_le_mul_of_nonneg_left (aux_sym_10046 v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, aux_eq_lem_15528 (aux_sym_5026 g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      aux_sym_8639 D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * aux_sym_8639 D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (aux_sym_5026 u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← aux_eq_lem_15528 (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have aux_sym_5336 := (hN _ _).1 hu z
    have aux_sym_5555 := (hN _ _).1 hu (t (s a) *ᵥ z)
    have aux_sym_3657 := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have aux_sym_9236 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at aux_sym_5555 aux_sym_3657
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at aux_sym_9236
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, aux_eq_lem_15528 (aux_sym_5026 g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have aux_sym_4183 : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left aux_sym_4183 aux_sym_6612]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, aux_sym_6666] at q
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := w.aux_sym_5198 g.1 g.2 (aux_sym_6666 g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨aux_sym_6198, n 0 a aux_sym_6198 u hu fa⟩, aux_sym_6682, n 1 b aux_sym_6682 v aux_sym_6589 fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at aux_sym_6603
  exact ⟨⟨z, aux_sym_2634⟩, ⟨aux_sym_7014 0, aux_sym_7014 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, aux_sym_6603⟩, aux_sym_619⟩
theorem aux_sym_3763 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_3546 : aux_sym_8323) (ha : auxDef_4686) (ke : auxDef_3462) (aux_sym_6833 : AuxStruct65 R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.AuxNs165 (fun g x => aux_sym_10170 D g x) fun x => aux_decl_156 D x) (t0 : 0 < τ) {B : ℝ} (aux_sym_10729 : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : aux_sym_6047 D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.aux_sym_8435 U ∧ ∀ h : AuxNs233 gp D,
      ‖U (h • S.y).1 / aux_sym_10170 D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = aux_sym_10170 D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : AuxNs233 gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * aux_sym_10170 D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / aux_sym_10170 D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := ke D ν R hν aux_sym_6833 k hk
  replace aux_sym_9236 := aux_sym_9236 _ (one_le_pow₀ aux_sym_10729 (n := 2))
  let _ : MeasurableSpace (AuxNs233 gp D) := borel _
  have : BorelSpace (AuxNs233 gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := measure_lem (gp := gp) hν
  have c0 := S.aux_sym_65
  have aux_sym_9577 := one_pos.trans_le aux_sym_10729
  have aux_sym_2778 : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at aux_sym_5336
  simp only [em.setIntegral_map, em.integral_map] at aux_sym_5555 aux_sym_3657 aux_sym_9236
  rw [← aux_sym_2778] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
  obtain ⟨u, u1, aux_sym_8753⟩ := J.proj (aux_sym_212 cn aux_sym_3546 J aux_sym_2778) (aux_sym_4182 em) (aux_sym_10311 hA) (aux_sym_8152 cn hq) (aux_sym_7321 aux_sym_3546 hA aux_sym_2778) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos aux_sym_9577 t0) aux_sym_5336 aux_sym_5555 aux_sym_3657 (le_trans (setIntegral_mono_set aux_sym_5336.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((aux_sym_5119 t2 t0 aux_sym_9577).2 o)))) aux_sym_9236) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (aux_sym_10665.P.aux_sym_8271 ch).2 fun v aux_sym_6589 => ?_, by simp only [ex]; exact aux_sym_8753⟩
  obtain ⟨r, aux_sym_6612, r1, K, K1, K2, aux_sym_5953⟩ := aux_sym_10665.P.aux_sym_3679 ch aux_sym_6589
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(aux_decl_452 D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (aux_sym_5953 ha)⟩, fun _ => rfl⟩, ⟨aux_sym_3129 D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T aux_sym_6612 (fun g => (((aux_sym_10665.P.aux_sym_8271 ch).1 (aux_sym_10665.P.mem_of_complex_lem_2 cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (aux_sym_10170 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, aux_sym_5953 ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v aux_sym_6612) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem aux_sym_8541 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (ha : auxDef_4686) (ap : AuxNs3054) (hn : auxDef_1838) (ke : auxDef_3462) (h : aux_sym_10369 D t)
    (aux_sym_6833 : AuxStruct65 R D.n) (am : aux_sym_998 R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : aux_sym_6959 c η D D.y₀ t :=
    fun k aux_sym_5653 Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := aux_sym_9159.aux_lem_4264 (aux_sym_10665.P.aux_sym_283 (aux_sym_3129 D).2).2
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_17028 aux_sym_6833.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := aux_lem_28118 tr aux_sym_3546 gp cn hn h aux_sym_6833 am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (aux_lem_453 _).trans hc
  have hk := hc.trans (Nat.cast_le.2 aux_sym_5653)
  have P := fun τ t2 => aux_sym_3763 (τ := τ) hy hq t2 cn aux_sym_1771 aux_sym_3546 ha ke aux_sym_6833 ((((aux_lem_453 _).trans (aux_lem_453 _)).trans (aux_lem_453 _)).trans hk) hA J
  rw [← hC] at aux_sym_6544 aux_sym_1186 hc hk Q P
  have c0 := S.aux_sym_65
  have c1 := S.c1
  have aux_sym_5432 := exp_pos S.c
  have aux_sym_10280 : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (exp_le_lem_93 aux_sym_6544))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (exp_le_lem_93 (aux_sym_6544.trans (aux_lem_453 _)))).trans (aux_lem_453 _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, aux_sym_5336, hε⟩ := aux_sym_373 aux_sym_6544 Q.aux_sym_4538 ((Nat.cast_le.2 aux_sym_6833.2.1).trans aux_sym_1186) hk rfl
  have aux_sym_6736 : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left aux_sym_5432.le (by linarith)
  obtain ⟨-, -, a2, a3, aux_sym_6438, aux_sym_6135, -⟩ := Q.aux_sym_4329 (le_trans (by linarith) aux_sym_6736) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have aux_sym_9222 : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, aux_sym_9569 Q.aux_sym_10046 s0.le (show 0 < 17 by omega)]
  have aux_sym_5940 : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) aux_sym_6736) rfl s0 hδ s1 t0 t1 (aux_sym_6342 hy hq aux_sym_5336 hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_1186 aux_sym_5940.le, mul_pos c0 aux_sym_5940]) (by nlinarith) w) J hV hε aux_sym_5336 fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.aux_sym_2926 a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.aux_sym_6643 x).1.le k)] at this
  clear hε hV a2 a3 aux_sym_6438 aux_sym_6135 s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have aux_sym_9577 : 0 < ‖B‖ := by linarith
  have aux_sym_10729 := norm_pos_iff.1 aux_sym_9577
  obtain ⟨Φ, m1, aux_sym_1112, aux_sym_4233⟩ := aux_decl_26 hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_step_10051⟩, aux_sym_8753⟩ := P τ aux_sym_5336 t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos aux_sym_5432 t0)]) m1 aux_sym_1112
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_step_10051 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_step_54887 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.aux_sym_2804 g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (aux_sym_8753 g).1 (by positivity)
  · let γ' : AuxNs233 gp D := ⟨L.aux_sym_7426 ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : AuxNs233 gp D) (x : D.X), (((γ' * g) • x).1 ∈ aux_sym_4831 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ aux_sym_4831 D (l a)) ∧
        ((g • x).1 ∈ aux_sym_4831 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / aux_sym_10170 D (γ' * g).1 x ^ k =
          f a (g • x).1 / aux_sym_10170 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show aux_sym_10170 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨aux_decl_371 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.aux_sym_82 γ' (g • x))))⟩
    have := (aux_sym_8753 γ').2.1 (fun g => (aux_sym_4233 (γ' * g)).trans ((aux_sym_4233 g).trans (congrArg aux_sym_10991 ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_step_54887 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have aux_sym_6682 : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.aux_sym_9041 o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.aux_sym_1569 a o').1⟩
  have aux_sym_8407 := (aux_sym_8753 g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono aux_sym_6682).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, aux_sym_1323, aux_sym_1492⟩, aux_sym_4257⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right aux_sym_6736 t0.le))
    rw [aux_sym_4233 (g * g')]
    refine aux_lem_8120 ⟨_, a, x, aux_sym_1323, aux_sym_1492, rfl⟩ (pow_ne_zero k (J.aux_sym_82 g' S.y)) ?_
    rintro _ ⟨a, x, aux_sym_1323, aux_sym_1492, rfl⟩
    obtain ⟨aux_sym_9620, aux_sym_4065⟩ := aux_sym_4257 a x aux_sym_1323 aux_sym_1492
    refine ⟨by rw [norm_div, div_le_iff₀ aux_sym_9577]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right aux_sym_4065 aux_sym_9577.le
  have aux_sym_6691 := ((p2 1 (by rw [one_smul, S.aux_sym_154]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.aux_sym_154]; positivity)).2
  have aux_sym_5404 := (J.aux_sym_2804 g (f a (g • S.y).1) k).symm.trans_le ((w.aux_sym_2926 a).2 _ m)
  refine (J.aux_sym_2804 g _ k).trans_le ?_
  rw [show aux_sym_10170 D (1 : AuxNs233 gp D).1 S.y = 1 from J.aux_sym_62 _, one_pow, mul_one, mul_one, one_smul, S.aux_eq_zero_lem_1386] at aux_sym_6691
  simp only [Pi.sub_apply]
  beta_reduce at aux_sym_8407
  generalize φ 0 = P, aux_sym_10170 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at aux_sym_8407 aux_sym_6691 aux_sym_5404 ⊢
  have aux_sym_9087 : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one aux_sym_9577]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have aux_sym_4226 : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right aux_sym_10280 aux_sym_5432.le]
  have aux_sym_7089 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := aux_sym_8407.trans ((add_le_add le_rfl (mul_le_mul aux_sym_4226
    (add_le_add le_rfl aux_sym_9087) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ aux_sym_9577, ← norm_mul, sub_mul, div_mul_cancel₀ _ aux_sym_10729, div_mul_eq_mul_div] at aux_sym_7089
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem aux_sym_4865 : auxDef_995 := fun cn aux_sym_1771 tr aux_sym_3546 gp ha ap hn ke D y t η R c aux_sym_6833 i h am hη hc =>
  have e := aux_eq_lem_1843 (i 0).2.2.2
  aux_lem_31953 cn tr gp (i 0).2.2.2 (aux_sym_8541 (D := aux_sym_8370 (i 0).2.2.2) cn aux_sym_1771 tr aux_sym_3546 gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ aux_sym_6833 am hη hc)
end aux_sym_4729.AuxNs915
