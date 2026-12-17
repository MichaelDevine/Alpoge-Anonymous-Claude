import Proofs.Matrix.MatrixLinearMapRingHom5
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exp_le_lem_239 (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem exp_le_lem_72 (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem exp_le_lem_202 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_step_30850 : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := aux_le_lem_373 (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have aux_sym_5944 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ aux_sym_5944 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ aux_sym_5944 (Nat.succ_ne_zero _)
  have aux_sym_10106 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (aux_sym_10106.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem aux_lem_6711 : auxDef_10841 := by
  intro aux_sym_4350 aux_sym_3490 aux_sym_9088 aux_sym_2347 ch aux_sym_9222 prop aux_sym_10434 aux_sym_863 aux_sym_5145 g c₀
  obtain ⟨C, hC, hE⟩ := aux_sym_2347 g
  obtain ⟨C₃, -, hT⟩ := aux_sym_9222 g
  obtain ⟨cF, hF⟩ := aux_sym_10434 g
  obtain ⟨c₁, h₁⟩ := aux_sym_863 g c₀
  obtain ⟨c₂, h₂⟩ := aux_sym_5145 g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exp_le_lem_202 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_step_4428, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, aux_sym_6589, aux_sym_3246⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_step_4428
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_step_1097, 𝔥, N, h_step_39911, hpr, hN⟩ := aux_sym_3246 t₁ ht₁
  have F := D.aux_sym_425
  obtain ⟨h_step_6258, hc0, -, h_step_13602, h0⟩ := D.base
  rw [← hc0] at h0
  have h_step_11691 := F.mem τ₀ h_step_13602 false
  have hS := F.mem τ hτ false
  have aux_sym_9307 : ∀ (t : aux_sym_3628 g) (𝔩 : Lie g), auxDef_4041 𝔩 t → aux_sym_5787 𝔩 t := fun t 𝔩 h => ((aux_sym_9088 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_step_39911, ⟨hpr.1, fun X => ⟨aux_sym_387 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_step_51685 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_step_10441 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (exp_le_lem_72 k').trans (Real.exp_le_exp.2 h_step_51685)
  have h_step_28776 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_step_1054 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have aux_sym_8118 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have aux_sym_4104 : 2 ≤ B := aux_sym_8118.trans (exp_le_lem_239 U)
  have aux_sym_7699 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have aux_sym_8407 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact exp_le_lem_239 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have aux_sym_6691 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact exp_le_lem_239 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have aux_sym_5404 : aux_sym_5701 B v := aux_lem_804 aux_sym_6589 (Real.exp_le_exp.2 (by nlinarith))
  have aux_sym_5952 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ aux_sym_5808 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → aux_sym_5701 B (aux_sym_822 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine aux_lem_804 ((((hE _ h_step_11691).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ aux_sym_6691)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_step_10441 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_step_30061⟩ := hF (aux_sym_7674 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen aux_sym_4104 (fun γ hγ => by
      have h := (((hE _ h_step_11691).2.2.2 _ (F.mem _ (F.aux_sym_472 γ τ₀ h_step_13602) false)).2 _ aux_sym_7699 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨aux_lem_804 h.1 aux_sym_8407, aux_lem_804 h.2 aux_sym_8407⟩) aux_sym_5404 τ hτ
    (aux_sym_5952 0 (Nat.zero_le _) _ hS (by
      rw [h_step_1097]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_step_6258 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (aux_sym_9307 _ _ h_step_39911) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_step_6258).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : aux_sym_47 (ρ false γ).1 (τ false) ∈ aux_sym_5808 g := F.mem _ (F.aux_sym_472 γ τ hτ) false
      have hw : sym (auxDef_2809 (ρ false γ) (a.β t₁)) = aux_sym_47 (ρ false γ).1 (τ false) := by
        rw [auxDef_2809, ← h_step_1097, (aux_sym_4350 g).1 _ hS']
      have hw' : auxDef_2809 (ρ false γ) (a.β t₁) ∈ aux_sym_7103 g := by
        change sym _ ∈ aux_sym_5808 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_step_6258 (hΦ p q) hst
        (fun w hw he => ((h_step_30061 w hw).2 B B aux_sym_4104 (aux_sym_5952 k' le_rfl _ hw he)).1 (iff_of_matrix_lem_4.2 aux_sym_5404) p q)
        (fun z hz => by
          obtain ⟨aux_sym_7014, t, ht, aux_sym_619, 𝔩, N', aux_sym_2634, aux_sym_6603, -⟩ := aux_sym_3246 z hz
          have h1 := (hT 𝔩 _ N' v (aux_sym_9307 _ _ aux_sym_2634) aux_sym_6603).1
          have h2 := F.mem t ht false
          rw [aux_sym_619] at h1 h2
          exact ⟨aux_sym_7014, by rw [(h_step_30061 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_step_30061 _ hw').2 B _ aux_sym_4104 (aux_sym_5952 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_step_39911.1.2.1,
    ((aux_sym_3490 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (aux_sym_9307 _ _ h_step_39911) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end aux_sym_9078.aux_sym_6091.aux_sym_6404
