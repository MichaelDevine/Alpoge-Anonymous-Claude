import Proofs.MvPolynomial.MvpolyMatrixSubmodule80
import Proofs.MvPolynomial.MvpolyMatrixComplexLe5
import Proofs.Matrix.MatrixComplexFilterLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix Complex aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.H Metric
open aux_sym_6671.aux_sym_298 (AuxStruct92 complexDef_360)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 aux_le_lem_2048 finset_card_le_of_norm_lem)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 iff_of_matrix_lem_4 aux_le_lem_373)
variable {g : AuxStruct92}

theorem aux_lem_538 (aux_sym_6077 : aux_sym_9078.aux_sym_6091.aux_sym_8464) {k n : ℕ} {a b : aux_sym_10005 g} {f : complexDef_360 g → ℂ} {M : ℝ} {Z : Finset ℂ} (ha : a.aux_decl_7)
    (hf : DifferentiableOn ℂ f g.X) (s : AuxNs1675 AuxStruct17 k a b) (hM : ∀ w ∈ g.X, ‖f w‖ ≤ M)
    (aux_sym_5944 : ∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) (hn : n * 2 ^ k ≤ Z.card) :
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n := by
  obtain ⟨x, rfl, rfl, hx⟩ := s
  have h2 := fun (e : aux_sym_10005 g) (o : e.aux_decl_7) => aux_sym_6077 (fun t => f (e.β t)) e.c e.R M o.1 (hf.comp o.2.1.differentiableOn o.2.2)
    fun t ht => hM _ (o.2.2 (closedBall_subset_ball (half_lt_self o.1) ht))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (ha.2.2 (mem_ball_self ha.1)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 _ ha).2 Z aux_sym_5944 t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) M0)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := hx i (by omega)
      have aux_sym_8407 := a1.1
      have aux_sym_6691 := a2.1
      have aux_sym_5404 := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have aux_sym_9087 := (abs_le.1 aux_sym_6438).1
      have aux_sym_7089 : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have aux_sym_4226 := (h2 _ a1).1 _ (ih (j + 1) (by omega)) t aux_sym_7089
      rw [← aux_sym_6135 ⟨closedBall_subset_ball (by linarith) aux_sym_7089, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (aux_sym_4226.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  exact fun t ht => by simpa using h3 k 0 rfl t ht

theorem aux_sym_373 (c₀ n K : ℕ) : ∃ p c : ℕ, K ≤ p ∧ ∀ Y R : ℝ, 2 ≤ Y → Real.exp (-Y) ≤ R → ∃ J Q : ℕ, 0 < Q ∧ J ≤ Q ∧
    (J : ℝ) / Q ≤ R / 18 ∧ (3 * Real.exp Y ^ p) ^ n * (Real.exp Y ^ p) ^ 4 ≤ J ∧ (Y + Real.log Q) ^ c₀ ≤ Y ^ c ∧
      (Y + Real.log Q) ^ c₀ * Real.exp Y ^ K ≤ Real.exp Y ^ p := by
  obtain ⟨m, hm⟩ := aux_le_lem_2048 (c₀ * (n + 4)) ((K + c₀) * (n + 4) + n + 6)
  obtain ⟨p, hp⟩ : ∃ p, p = (m + 1) * c₀ + K := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (p + 1) * n + p * 4 := ⟨_, rfl⟩
  have aux_sym_3558 : (d + 6 : ℝ) ≤ 2 ^ m := by
    have : d + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hd, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c, hc⟩ := aux_le_lem_373 ((d + 6) ^ c₀) c₀
  refine ⟨p, c, by omega, fun Y R hY hR => ?_⟩
  have e0 := Real.add_one_le_exp Y
  have e1 : 1 ≤ R * Real.exp Y := (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-Y) * Real.exp Y = 1).ge.trans
    (mul_le_mul_of_nonneg_right hR (Real.exp_pos Y).le)
  have aux_sym_7579 := (Real.exp_pos _).trans_le hR
  have e2 : ∀ x : ℝ, 0 < x → x ≤ Real.exp Y ^ (4 + (d + 1)) → Y + Real.log x ≤ (d + 6) * Y := fun x x0 h => by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp x0] at h
    push_cast at h
    linarith
  generalize Real.exp Y = E at *
  have aux_sym_5432 : 0 < E := by linarith
  have aux_sym_1323 := Nat.le_ceil (18 * E)
  have q0 : 0 < ⌈18 * E⌉₊ := Nat.ceil_pos.2 (by positivity)
  have aux_sym_9461 : 0 < ⌈E ^ d⌉₊ := Nat.ceil_pos.2 (by positivity)
  have a := pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _))
    (e2 (⌈18 * E⌉₊ * ⌈E ^ d⌉₊ : ℕ) (Nat.cast_pos.2 (mul_pos q0 aux_sym_9461)) (by
      have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have a2 := (Nat.ceil_lt_add_one (show 0 ≤ E ^ d by positivity)).le
      have a3 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have aux_sym_6438 : 1 ≤ E ^ d := one_le_pow₀ (by linarith)
      rw [pow_add, Nat.cast_mul, pow_succ E 3, pow_succ E d]
      exact mul_le_mul (by nlinarith) (by nlinarith) (Nat.cast_nonneg _) (by positivity))) c₀
  refine ⟨⌈E ^ d⌉₊, _, mul_pos q0 aux_sym_9461, Nat.le_mul_of_pos_left _ q0, ?_, le_trans ?_ (Nat.le_ceil _),
    a.trans ((mul_pow _ _ _).trans_le (hc Y hY)), ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.2 (mul_pos q0 aux_sym_9461)), Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
  · rw [hd, pow_add E, pow_mul E, pow_mul E, pow_succ' E p]
    gcongr
    linarith
  · rw [hp, pow_add E, pow_mul E, pow_succ E m]
    exact mul_le_mul_of_nonneg_right (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul
      (aux_sym_3558.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith) (by positivity)) _)) (by positivity)

theorem aux_sym_10007 : auxDef_10841 := fun aux_sym_10256 aux_sym_6077 eq ch aux_sym_3763 aux_sym_10434 aux_sym_5145 D c₀ => by
  obtain ⟨aux_sym_9789, hE⟩ := eq D
  obtain ⟨cH, hH⟩ := ch D
  obtain ⟨aux_sym_6792, hP⟩ := aux_sym_3763 D
  obtain ⟨cF, hF⟩ := aux_sym_10434 D
  obtain ⟨c₂, h₂⟩ := aux_sym_5145 D
  obtain ⟨K, hK⟩ : ∃ K, K = (cH + 1) * (2 * c₂ + 2) := ⟨_, rfl⟩
  obtain ⟨p, c, hp, hn⟩ := aux_sym_373 c₀ (Fintype.card (Fin D.n) * Fintype.card (Fin D.n)) (K * (aux_sym_9789 + 1) * (aux_sym_6792 + 1) + (2 * cF + 1 + c₂))
  refine ⟨c, fun g R Γ 𝒯 A a Y ⟨hY, F, gen, ⟨ok, c0, hR, mem⟩, ⟨k, hk, hch⟩, aux_sym_6827⟩ hb => ?_⟩
  obtain ⟨J, Q, aux_sym_9284, h_step_42608, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := hn Y a.R hY hR
  have aux_sym_8248 : ∀ j : ℕ, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → (2 : ℝ) ^ ((cH + 1) * (j + 1)) ≤ Real.exp Y ^ K := fun j h => by
    refine (aux_sym_9078.aux_sym_6091.aux_sym_6404.exp_le_lem_72 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hK]
    push_cast
    rw [mul_assoc]
    gcongr
  have e0 := Real.add_one_le_exp Y
  generalize Real.exp Y = E at *
  have up : ∀ {i j : ℕ}, i ≤ j → E ^ i ≤ E ^ j := pow_le_pow_right₀ (by linarith)
  have K1 : 1 ≤ K := hK ▸ Nat.mul_pos (by omega) (by omega)
  have aux_sym_10280 : ∀ {j : ℕ}, 1 ≤ j → E ≤ E ^ j := fun h => (pow_one E).ge.trans (up h)
  have p1 : K * (aux_sym_9789 + 1) ≤ p := by nlinarith [Nat.zero_le (K * (aux_sym_9789 + 1) * aux_sym_6792)]
  have p2 : K ≤ K * (aux_sym_9789 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have E2 : 2 ≤ E := by linarith
  have aux_sym_7296 : 2 ≤ E ^ p := E2.trans (aux_sym_10280 (by omega))
  have aux_sym_7579 := ok.1
  have aux_sym_2679 : ∀ {b : aux_sym_10005 g}, b.aux_decl_7 → ∀ t ∈ closedBall b.c (b.R / 18), b.β t ∈ g.X := fun o t h =>
    o.2.2 (closedBall_subset_ball (by linarith [o.1]) h)
  have cc : a.c ∈ closedBall a.c (a.R / 18) := mem_closedBall_self (by linarith)
  have aux_sym_5952 : ∀ (j : ℕ) b, (j + 1 : ℝ) ≤ (2 * c₂ + 2) * Y → AuxNs1675 AuxStruct17 j a b → ∀ t ∈ closedBall b.c (b.R / 18),
      ‖R.pt false (b.β t)‖ ≤ E ^ (K * (aux_sym_9789 + 1)) ∧ ∀ γ ∈ D.aux_sym_5807 3, R.pt false (b.β t) = aux_sym_47 γ (R.pt false (a.β a.c)) →
        aux_sym_5701 (E ^ p) γ.1 ∧ aux_sym_5701 (E ^ p) γ⁻¹.1 := fun j b h s t ht => by
    obtain ⟨o, q⟩ := (hH g R j a ok).1 b s
    have := (((hE _ (R.mem false _ (aux_sym_2679 ok _ cc)).1).2 _ (R.mem false _ (aux_sym_2679 o t ht)).1).2 _
      (q t (closedBall_subset_closedBall (by linarith [o.1]) ht) false)).2 (E ^ K) (E2.trans (aux_sym_10280 K1))
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ cH.le_succ)).trans (aux_sym_8248 j h)) (c0 ▸ hb.trans (aux_sym_10280 K1))
    have l := Nat.mul_le_mul_left K aux_sym_9789.le_succ
    rw [← pow_mul] at this
    exact ⟨this.1.trans (up l), fun γ m e => (this.2 γ m e).imp (aux_lem_804 · (up (l.trans p1))) (aux_lem_804 · (up (l.trans p1)))⟩
  have c2 : (0 : ℝ) ≤ c₂ := c₂.cast_nonneg
  have h0 := aux_sym_5952 0 a (by push_cast; nlinarith) ⟨fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have le : ∀ j < J, (j : ℝ) / Q ≤ a.R / 18 := fun j h =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h.le) Q.cast_nonneg).trans n1
  have nb : ∀ j < J, (j : ℂ) / Q ∈ closedBall a.c (a.R / 18) := fun j h => by
    rw [c0, mem_closedBall_zero_iff, norm_div, norm_natCast, norm_natCast]
    exact le j h
  have key : ∀ j < J, ∃ v, aux_sym_5701 (E ^ p) v ∧ ∃ U N, auxDef_4041 D U (R.pt false (a.β (j / Q))) ∧ D.AuxNs244 U N v ∧ (N : ℝ) ≤ Y ^ c :=
    fun j h => by
    obtain ⟨N, ⟨U, a1, a2, a3⟩, aux_sym_6438⟩ := aux_sym_6827 j Q aux_sym_9284 (h.le.trans h_step_42608) (by linarith [le j h])
    obtain ⟨v, aux_sym_6589⟩ := ((aux_sym_10256 D U _ (aux_lem_4423 a1)).2.1 N).1 a3
    refine ⟨v, aux_lem_804 ((hP U _ N v (aux_lem_4423 a1) aux_sym_6589).1 _ (E2.trans (aux_sym_10280 (K1.trans p2))) (h0 _ (nb j h)).1) (le_trans ?_ aux_sym_9071),
      U, N, ⟨a1, a2⟩, aux_sym_6589, aux_sym_6438.trans aux_sym_1186⟩
    rw [← pow_mul]
    exact mul_le_mul aux_sym_6438 (up ((Nat.mul_le_mul_left _ aux_sym_6792.le_succ).trans (Nat.le_add_right _ _))) (by positivity)
      (N.cast_nonneg.trans aux_sym_6438)
  choose! v aux_sym_6589 using key
  obtain ⟨w, P, aux_sym_1323, aux_sym_1492⟩ : ∃ (w : aux_sym_5046 D.n ℤ) (P : Finset ℕ), (E ^ p) ^ 4 ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    finset_card_le_of_norm_lem J v _ _ (by linarith) (by positivity) (fun j h => (aux_sym_6589 j h).1) aux_sym_6544
  obtain ⟨i, hi⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) aux_sym_1323))
  obtain ⟨h_step_56065, rfl⟩ := aux_sym_1492 i hi
  obtain ⟨aux_sym_5404, U, N, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_6589 i h_step_56065
  have τ := mem (i / Q) (c0 ▸ closedBall_subset_ball (by linarith) (nb i h_step_56065))
  have aux_sym_4684 := (hP U _ N _ (aux_lem_4423 u1.1) aux_sym_8753).2.1
  obtain ⟨Φ, hΦ⟩ := hF (aux_sym_7674 (v i))
  have aux_sym_5336 : ((c₂ * (k + 1) + 1 : ℕ) + 1 : ℝ) ≤ (2 * c₂ + 2) * Y := by push_cast; nlinarith
  have aux_sym_5555 := ((pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (cH * (c₂ * (k + 1) + 1 + 1))] :
    c₂ * (k + 1) + 1 ≤ _)).trans (aux_sym_8248 _ aux_sym_5336)).trans (up (p2.trans p1))
  have aux_sym_3657 : ((2 * cF + 1 + c₂ : ℕ) : ℝ) ≤ E ^ p := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    ((pow_le_pow_left₀ zero_le_two E2 _).trans (up ((Nat.le_add_left _ _).trans hp)))
  refine ⟨_, τ, U, N, u1, ⟨aux_sym_8753.1, fun a => ⟨_, aux_sym_8753.2 a⟩⟩, aux_sym_10939, fun t ht => ⟨(F.mem t ht).1 _, u1.1.2.1, (aux_sym_4684 _).1
    (h₂ Γ _ 𝒯 A _ F gen aux_sym_7296 ((E ^ p) ^ cF * ((E ^ p) ^ cF * E ^ p * (1 / 4) ^ (⌈E ^ p⌉₊ * (2 * cF + 1 + c₂)))) _
      (fun γ m => (aux_sym_5952 k _ (by nlinarith) (hch γ m) _ cc).2 _ (R.ρ false γ).2 ((R.mem false _ (aux_sym_2679 ok _ cc)).2 γ)) aux_sym_5404 _ τ
      ((h0 _ (nb i h_step_56065)).1.trans (up p1)) ((aux_sym_4684 _).2 (aux_lem_4423 u1.1).2.2) ?_ (fun γ m => ?_) t ht)⟩⟩
  · generalize E ^ p = B at aux_sym_7296
    have : B ≤ 4 ^ ⌈B⌉₊ := (Nat.le_ceil B).trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le)
    calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by ring
      _ ≤ (4 ^ ⌈B⌉₊) ^ (2 * cF + 1 + c₂) * (1 / 4) ^ (⌈B⌉₊ * (2 * cF + 1 + c₂)) := by gcongr
      _ = 1 := by rw [← pow_mul, ← mul_pow]; norm_num
  · have s := (hH g R k a ok).2 Γ A c₂ γ hch m
    have e := (R.mem false _ (aux_sym_2679 ok _ (nb i h_step_56065))).2 γ
    change aux_sym_5701 _ (aux_sym_4596 (aux_sym_47 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) (aux_sym_47 (R.ρ false γ).1 (R.pt false (a.β (i / Q)))) _)
    rw [← e]
    refine ((hΦ _ (e ▸ (F.mem _ ((F.mem _ τ).2 γ)).1 false)).2 _ _ aux_sym_7296).2 ((aux_sym_5952 _ _ aux_sym_5336 s _ (nb i h_step_56065)).1.trans (up p1)) fun b x y =>
      aux_lem_538 aux_sym_6077 (f := fun z => MvPolynomial.eval (D.co D.y₀ (R.pt false z)) (Φ b x y))
        (Z := P.map ⟨fun j : ℕ => (j : ℂ) / Q, fun _ _ h => Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 aux_sym_9284.ne')).1 h)⟩) ok
        (fun z h => (aux_sym_9078.AuxNs20.aux_sym_3368 _ z (aux_sym_6671.N.MatrixDetNs5.complex_analytic_iff_lem_4.2 (R.aux_sym_5420 false z h)) _).differentiableAt.differentiableWithinAt) s
        (fun z h => ((hΦ _ (R.mem false z h).1).2 _ _ aux_sym_7296).1 (iff_of_matrix_lem_4.2 aux_sym_5404) b x y) (fun z h => ?_) ?_ _ (nb i h_step_56065)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨jJ, e⟩ := aux_sym_1492 j hj
      obtain ⟨-, U', N', r1, r2, -⟩ := aux_sym_6589 j jJ
      exact ⟨nb j jJ, congrFun₂ (congrFun ((hΦ _ r1.1.1).1
        (e ▸ ((hP U' _ N' _ (aux_lem_4423 r1.1) r2).2.1 _).2 (aux_lem_4423 r1.1).2.2)) b) x y⟩
    · rw [Finset.card_map, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
      generalize E ^ p = B at aux_sym_7296 aux_sym_5555 aux_sym_3657 aux_sym_1323
      have : (⌈B⌉₊ : ℝ) ≤ B ^ 2 := (Nat.ceil_lt_add_one (by linarith)).le.trans (by nlinarith)
      refine le_trans ?_ aux_sym_1323
      rw [pow_succ B 3, pow_succ B 2]
      gcongr

end aux_sym_6671.aux_sym_4730.Ab
