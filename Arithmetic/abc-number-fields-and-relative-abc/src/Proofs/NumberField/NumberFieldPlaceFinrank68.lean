import Proofs.WittVector.WittNumberFieldPlaceDefs6
import Proofs.WittVector.WittNumberFieldPlaceMem
import Proofs.NumberField.NumberFieldFinrankLogLe25
import Proofs.NumberField.NumberFieldPlaceValuation21

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.One Real AuxNs3317 aux_sym_5167.aux_sym_10058

theorem aux_lem_30212 : auxDef_3755 := by
  classical
  rintro aux_sym_4795 arch F _ _ σ _ _ r r' s K k D W l' 𝓛 c₀ ε x V A ν J Λ hr hK hk h_step_54600 h_step_5674 hl h_step_31185
      ⟨-, -, m, m0, hΛ, hB, hB'⟩ aux_sym_5952 hH
    ⟨S, o, o', aux_sym_10285, hG, ho⟩ z
  choose B hB using hB
  choose B' hB' using hB'
  have x0 := h_step_31185.ne_zero
  have h_step_11504 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr ε, Fintype.card_fin, Fintype.card_fin]
  have aux_sym_5737 : 0 < W := lt_of_lt_of_le (by positivity) (hl.trans (h_step_54600.trans h_step_5674))
  have aux_sym_4170 : (1 : ℝ) ≤ W := Nat.one_le_cast.2 aux_sym_5737
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have h_step_25883 : 0 ≤ Λ := (aux_sym_349.aux_le_lem_8466 m).trans hΛ
  have aux_sym_10280 : 1 ≤ aux_sym_7889 F := by
    unfold aux_sym_7889
    linarith [log_nonneg d1, (aux_lem_28781 F).1]
  push_cast at aux_sym_5952
  have aux_sym_6704 : 100 * (aux_sym_7889 F + Λ) ≤ J := le_trans (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_nonneg K0 (sq_nonneg ((W : ℝ) + 1))]) (by linarith)) aux_sym_5952
  have aux_sym_9461 : 0 ≤ J := by linarith
  have h_step_29621 := mul_nonneg K0 aux_sym_9461
  obtain ⟨n, hn⟩ : ∃ n : AbsoluteValue F ℝ → ℝ, ∀ w, n w = ∑ l, |log (w (x l))| := ⟨_, fun _ => rfl⟩
  have n0 : ∀ w, 0 ≤ n w := fun w => hn w ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have aux_sym_1545 : ∀ w l, |log (w (x l))| ≤ n w := fun w l =>
    hn w ▸ Finset.single_le_sum (f := fun l => |log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
  have aux_sym_6700 : ∀ T : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * n v.1 + ∑ w ∈ T, n w.1 ≤
      2 * (finrank ℚ F * (K * J)) := fun T => by
    simp only [hn, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun l _ => log_sum_le_of_place_lem_4 (x l) T).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have h_step_24699 : 0 ≤ ∑ v : InfinitePlace F, v.mult * n v.1 :=
      Finset.sum_nonneg fun v _ => mul_nonneg v.mult.cast_nonneg (n0 _)
  obtain ⟨N, hN⟩ : ∃ N : FinitePlace F → ℕ, ∀ w, N w = ∑ l, (order w (x l)).natAbs :=
      ⟨_, fun _ => rfl⟩
  have nN : ∀ w : FinitePlace F, n w.1 = N w * placeIdealLogDef_3 w := fun w => by
    rw [hn, hN, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => (congrArg abs (log_lem_8 w (x0 l))).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (lt_of_place_lem_19 w), Nat.cast_natAbs, Int.cast_abs]
  have fin : (Function.support fun w : FinitePlace F => n w.1).Finite :=
    (Set.finite_iUnion fun l => log_lem_67 (x l)).subset fun w h => by
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hn _).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨l, abs_ne_zero.1 h⟩
  obtain ⟨U, S₀, aux_sym_7338, U₁, U₂, U₃, U₄⟩ := aux_sym_4795 F (fun w => n w.1) W aux_sym_5737 fin fun w => by
    rcases Nat.eq_zero_or_pos (N w) with h | h
    · exact .inl (by rw [nN, h, Nat.cast_zero, zero_mul])
    · exact .inr ((le_mul_of_one_le_left (lt_of_place_lem_19 w).le (Nat.one_le_cast.2 h)).trans
          (nN w).ge)
  rw [finsum_eq_sum _ fin] at U₁ U₄
  have h_step_17032 := aux_sym_6700 fin.toFinset
  obtain ⟨t, t₁, t₂⟩ := arch F (fun v => n v.1 / W) fun v => div_nonneg (n0 _) W.cast_nonneg
  have tpos : ∀ v : InfinitePlace F, 0 < -log (v t) := fun v => by
    linarith [(t₂ v).1, div_nonneg (n0 v.1) W.cast_nonneg]
  have t0 : t ≠ 0 := fun h => by simpa [h] using tpos (Classical.arbitrary _)
  obtain ⟨M, M0, M₁, M₂⟩ : ∃ M : ℕ, M ≠ 0 ∧ exp Λ ≤ M ∧ log M ≤ Λ + 1 :=
    ⟨⌈exp Λ⌉₊, (Nat.ceil_pos.2 (exp_pos Λ)).ne', Nat.le_ceil _,
        (log_le_iff_le_exp (Nat.cast_pos.2 (Nat.ceil_pos.2
      (exp_pos Λ)))).2 (by
        rw [exp_add]
        nlinarith [Nat.ceil_lt_add_one (exp_pos Λ).le, one_le_exp h_step_25883, add_one_le_exp (1 : ℝ)])⟩
  replace aux_sym_7338 : (U : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 aux_sym_7338
  replace m0 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 m0
  let u : Bool × Bool → Fˣ := fun b => if b.2 then
      (if b.1 then (Units.mk0 (M : F) (Nat.cast_ne_zero.2 M0))⁻¹
    else Units.mk0 t t0) else if b.1 then Units.mk0 _ m0 else Units.mk0 _ aux_sym_7338
  have u₁ : (u (false, false) : F) = U := rfl
  have aux_sym_2424 : (u (true, false) : F) = m := rfl
  have u₃ : (u (false, true) : F) = t := rfl
  have u₄ : (u (true, true) : F) = (M : F)⁻¹ := rfl
  clear_value u
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have P0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos W).ne'
  have pole : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, (e l).natAbs ≤ W) → ((W + ∑ l, (e l).natAbs : ℕ) : ℝ) ≤
      (K + 1) * W := fun e h => by
    have := (Finset.sum_le_card_nsmul _ _ W fun l _ => h l).trans (Nat.mul_le_mul_right W h_step_11504)
    exact_mod_cast (by linarith : W + ∑ l, (e l).natAbs ≤ (K + 1) * W)
  have aux_sym_4818 : (0 : ℝ) ≤ D - l' := sub_nonneg.2 (Nat.cast_le.2 h_step_54600)
  obtain ⟨b, hb⟩ : ∃ b : AbsoluteValue F ℝ → ℝ, ∀ w, b w =
      D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
      (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w m) - (K + 1) * W * log (w (primorial W)) +
      (D - l' + K + 2) * n w := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : AuxStruct121 σ s 𝓛.s r → F, ∀ κ, β κ = aux_decl_310 u κ.real (κ.aux_sym_5421 z D W l') :=
      ⟨_, fun _ => rfl⟩
  have h_step_29227 : ∀ v : InfinitePlace F, ∃ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W ∧
      (∀ i, v (aux_decl_310 u κ.real (κ.aux_sym_201 z i)) ≤ 1) ∧
      log (v (β κ)) + l' * o' v ≤ b v.1 + J := fun v => by
    have nat : ∀ j : ℕ, v.1 (j : F) = j := fun j => by
      rw [← InfinitePlace.coe_apply, ← InfinitePlace.norm_embedding_eq, map_natCast,
          Complex.norm_natCast]
    have M₃ : W * -log (v.1 t) ≤ n v.1 + 3 * W := by
      have := mul_le_mul_of_nonneg_left (t₂ v).2 W.cast_nonneg
      rwa [mul_add, mul_div_cancel₀ _ (by linarith), mul_comm (W : ℝ) 3] at this
    choose e e₁ e₂ using fun l => aux_lem_11782 v.1 (W := W) t0 (x0 l) (tpos v)
      ((aux_sym_1545 _ l).trans ((div_le_iff₀' (by linarith)).1
          ((le_add_of_nonneg_right zero_le_one).trans (t₂ v).1)))
    obtain ⟨κ, κ₁, κ₂, κ₃⟩ := aux_lem_7012 ε h_step_31185 v.1 ⟨2, true, e, .inr ⟨0, hr⟩, τ₀, B' v⟩ u D l'
        ⟨e₁, nofun, nofun⟩
      (by
        rintro (_ | _)
        · exact u₃ ▸ (log_nonpos_iff (apply_nonneg _ _)).1 (neg_pos.1 (tpos v)).le
        · rw [u₄, map_inv₀, nat]
          exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 M0.bot_lt)) (nat 2) nofun
              (fun l => u₃ ▸ e₂ l)
      ⟨(hB' v).1, fun a y h l => by
        rw [u₄, map_mul, map_inv₀, nat, inv_mul_le_iff₀ (by positivity), mul_one]
        exact ((hB' v).2 a y h l).trans M₁⟩ (O := o' v) fun C C0 h => (ho C C0).2 v fun a l => by
        obtain ⟨ρ, -, h₁, h₂⟩ := h a
        have := h₂ l
        rwa [h₁ nofun, zero_mul, sub_zero] at this
    refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (pole e e₁) (show 0 ≤ -log (v.1 t) from (tpos v).le)
    have h₂ : log (primorial W) ≤ W * 2 := (log_le_log (Nat.cast_pos.2 (primorial_pos W))
      (Nat.cast_le.2 (primorial_le_four_pow W))).trans (by
        rw [Nat.cast_pow, log_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
        exact mul_le_mul_of_nonneg_left (by push_cast; linarith [log_two_lt_d9]) W.cast_nonneg)
    have h₃ : ((Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) ≤ K * (W + 1) := by
      exact_mod_cast Nat.mul_le_mul h_step_11504 (Nat.succ_le_succ h_step_5674)
    have hm : log (v.1 m) ≤ Λ := le_trans (log_le_log (v.1.pos m0) (le_max_of_le_right
      ((InfinitePlace.norm_embedding_eq v _).ge.trans (norm_embedding_le_house _ _)))) hΛ
    have h₄ := (mul_le_mul_of_nonneg_left (add_le_add hm M₂) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h₃ (by linarith))
    have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ (K + 1) * W)
    have h₆ := mul_le_mul_of_nonneg_left M₃ (by positivity : (0 : ℝ) ≤ K + 1)
    have h₇ : 0 ≤ (K + 1) * (98 * W ^ 2 + 196 * W + 99) + (W + 1) *
        (100 * (K + 1) * W + 98 * K + 100) * Λ := by positivity
    have h₈ := mul_nonneg (by linarith : (0 : ℝ) ≤ D - l' + 1) (n0 v.1)
    have h₉ := mul_le_mul_of_nonneg_left aux_sym_10280 (by positivity : (0 : ℝ) ≤ 100 * (K + 1) * (W + 1) ^ 2)
    change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _
    rw [hb, u₃, u₄, map_inv₀, log_inv, nat, nat]
    linarith
  have key₁ : ∀ w : FinitePlace F, ∃ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W ∧
      (∀ i, w (aux_decl_310 u κ.real (κ.aux_sym_201 z i)) ≤ 1) ∧
      log (w (β κ)) + l' * o w ≤ b w.1 + (K + 1) * W * if w ∈ S₀ then -log (w U) else 0 :=
          fun w => by
    have lq := lt_of_place_lem_19 w
    have hP : log (w.1 (primorial W)) ≤ 0 := log_nonpos (apply_nonneg _ _)
      (show w _ ≤ 1 by simpa using aux_le_lem_6103 w (primorial W))
    have hP' := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (K + 1) * W) hP
    have main := fun (kind : Fin 3) e i₀ aux_sym_9018 hk hx (hq : kind = 1 →
        w U = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧ e = fun l => order w (x l)) =>
      aux_lem_7012 ε h_step_31185 w.1 ⟨kind, false, e, i₀, τ₀, B w⟩ u D l' (W := W) aux_sym_9018
        (by rintro (_ | _); exacts [u₁ ▸ aux_sym_1968 w U, aux_sym_2424 ▸ aux_sym_1968 w m])
            (FinitePlace.add_le w) hk hx
        ⟨(hB _).1, fun a y h l => aux_sym_2424 ▸ (hB _).2 a y h l⟩ (O := o w) fun C C0 h =>
            (ho C C0).1 w fun a => by
          obtain ⟨ρ, h₀, h₁, h₂⟩ := h a
          by_cases hk : kind = 1
          · obtain ⟨h₃, rfl⟩ := hq hk
            rw [map_mul, u₁, show w.1 U = _ from h₃,
                inv_mul_le_iff₀ (Nat.cast_pos.2 (lt_trans one_pos
              (HeightOneSpectrum.one_lt_absNorm _))), mul_one] at h₀
            exact ⟨ρ, h₀, h₂⟩
          · exact ⟨0, by simp, fun l => by
              have := h₂ l
              rw [h₁ hk, zero_mul] at this
              rwa [zero_mul]⟩
    simp only [u₁, aux_sym_2424] at main
    have exact : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, log (w.1 (x l)) = e l * log (w.1 U)) → ∀ l,
        w.1 (x l / 1 * (U : F) ^ (-e l)) ≤ 1 ∧ w.1 (1 / x l * (U : F) ^ (e l + 0)) ≤ 1 :=
            fun e h l => by
      have p₁ := w.1.pos (x0 l)
      have p₂ := w.1.pos aux_sym_7338
      constructor <;> rw [← log_nonpos_iff (w.1.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
        log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
            log_one, h] <;> simp
    have aux_sym_8639 := nN w
    have h₇ := n0 w.1
    have h₈ := mul_nonneg aux_sym_4818 h₇
    have h₉ := mul_nonneg K0 h₇
    have two : 0 < -log (w.1 U) → n w.1 ≤ W * -log (w.1 U) → ∀ y, -log (w.1 U) ≤
        y - log (w.1 (primorial W)) →
        ∃ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W ∧ (∀ i, w (aux_decl_310 u κ.real (κ.aux_sym_201 z i)) ≤ 1) ∧
          log (w (β κ)) + l' * o w ≤ b w.1 + (K + 1) * W * y := fun h₁ h₂ y h₃ => by
      choose e e₁ e₂ using fun l => aux_lem_11782 w.1 (W := W) aux_sym_7338 (x0 l) h₁ ((aux_sym_1545 _ l).trans h₂)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 2 e (.inr ⟨0, hr⟩) ⟨e₁, nofun, nofun⟩ nofun e₂ nofun
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _
      rw [hb]
      linarith [mul_le_mul (pole e e₁) h₃ h₁.le (by positivity)]
    split_ifs with hw
    · exact two (neg_pos.2 (log_neg (w.1.pos aux_sym_7338) (U₂ w hw).1)) (U₂ w hw).2 _
          ((le_sub_self_iff _).2 hP)
    by_cases h0 : N w = 0
    · obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 0 0 (.inr ⟨0, hr⟩) ⟨fun _ => aux_sym_5737.le, fun _ => rfl, nofun⟩ nofun
          (exact 0 fun l => by
        have := aux_sym_1545 w.1 l
        rw [aux_sym_8639, h0] at this
        simpa [-log_eq_zero] using this) nofun
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((0 : ℕ) : ℝ) - 0) * _ ≤ _
      rw [hb, Nat.cast_zero]
      linarith
    obtain ⟨hU, hW⟩ := (U₃ w hw).resolve_left
        (aux_sym_8639.trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 h0) lq.ne'))
    have h_step_3475 : -log (w.1 U) = placeIdealLogDef_3 w := by
      rw [show w.1 U = _ from hU, log_inv, neg_neg, placeIdealLogDef_3]
    by_cases h1 : w (primorial W) = 1
    · obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hN w).symm.trans_ne h0)
      have aux_sym_2739 : N w ≤ W := Nat.cast_le.1 (le_of_mul_le_mul_right (aux_sym_8639.ge.trans hW) lq)
      have le : ∀ l, (order w (x l)).natAbs ≤ W := fun l => (Finset.single_le_sum
        (f := fun l => (order w (x l)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
            (hN w ▸ aux_sym_2739)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 1 (fun l => order w (x l)) i₀
          ⟨le, nofun, fun _ => Int.natAbs_ne_zero.1 hi⟩
        (fun _ => ⟨eq_of_place_lem_50 w h1 (Int.natAbs_ne_zero.1 hi) (le _), fun _ => aux_le_lem_6103 w _⟩)
        (exact _ fun l => (log_lem_8 w (x0 l)).trans (by rw [← h_step_3475]; ring)) fun _ => ⟨hU, rfl⟩
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((D + 2 * ∑ l, (order w (x l)).natAbs : ℕ) : ℝ) - l') * _ ≤ _
      have := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left lq.le
        (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h0))).trans aux_sym_8639.ge) aux_sym_4818
      rw [hb, ← hN, h_step_3475, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
      linarith
    · refine two (h_step_3475 ▸ lq) (h_step_3475 ▸ hW) 0 ?_
      have e : log (w.1 (primorial W)) = _ := log_lem_8 w P0
      have neg : log (w.1 (primorial W)) < 0 :=
          hP.lt_of_ne fun h => h1 (eq_one_of_pos_of_log_eq_zero (w.1.pos P0) h)
      have pos : (1 : ℝ) ≤ order w (primorial W : F) := by
        exact_mod_cast (Int.cast_pos.1 ((mul_pos_iff_of_pos_right lq).1 (by linarith)) :
            0 < order w (primorial W : F))
      rw [h_step_3475, e]
      linarith [le_mul_of_one_le_left lq.le pos]
  choose κ κ₁ κ₂ κ₃ using h_step_29227
  choose κ' h_step_42326 h_step_28575 h_step_13537 using key₁
  refine ⟨u, κ, κ', ?_, ?_, κ₂, h_step_28575, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · refine u₁ ▸ (aux_sym_309.aux_le_lem_7866 U).trans (U₁.trans ?_)
      linarith [(div_le_iff₀' (by linarith)).2
          (show 3 * ∑ w ∈ fin.toFinset, n w.1 ≤ finrank ℚ F * (6 * (K * J)) by linarith)]
    · refine u₃ ▸ t₁.trans ?_
      have h₁ : ∑ v : InfinitePlace F, v.mult * (n v.1 / W) ≤ ∑ v : InfinitePlace F,
          v.mult * n v.1 :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (div_le_self (n0 _) aux_sym_4170) v.mult.cast_nonneg
      have h₂ := aux_sym_6700 ∅
      rw [Finset.sum_empty] at h₂
      linarith [(div_le_iff₀' (by linarith)).2
          (h₁.trans (show _ ≤ finrank ℚ F * (2 * (K * J)) by linarith))]
    · exact aux_sym_2424 ▸ (aux_sym_309.aux_le_lem_7866 m).trans (by linarith)
    · exact u₄ ▸ (aux_sym_286.aux_lem_26418 F M M0).2.trans (by linarith)
  · rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    exacts [κ₁ _, h_step_42326 _]
  simp only [← hβ]
  have fβ : (Function.support fun w : FinitePlace F => log (w (β (κ' w)))).Finite :=
    ((aux_lem_5109 𝓛.s W).biUnion fun κ _ => log_lem_67 (β κ)).subset fun w h =>
        Set.mem_biUnion (h_step_42326 w).1 h
  obtain ⟨T, hT⟩ := ((((((fβ.union (log_lem_67 (∏ l, x l))).union
      (log_lem_67 (∏ i, x (.inl i)))).union
    (log_lem_67 (m : F))).union (log_lem_67 (primorial W : F))).union S.finite_toSet).union
    S₀.finite_toSet).exists_finset_coe
  have sub := hT.ge
  simp only [Set.le_eq_subset, Set.union_subset_iff, Finset.coe_subset] at sub
  obtain ⟨⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₄⟩, s₅⟩, s₆⟩, s₇⟩ := sub
  have h_step_33554 : ∑ v : InfinitePlace F, v.mult * b v.1 + ∑ w ∈ T, b w.1 =
      (D - l' + K + 2) * (∑ v : InfinitePlace F, v.mult * n v.1 + ∑ w ∈ T, n w.1) := by
    have z₁ := place_log_eq_zero_lem (Finset.prod_ne_zero_iff.2 fun l _ => x0 l) T s₂
    have z₂ := place_log_eq_zero_lem (Finset.prod_ne_zero_iff.2 fun l _ => x0 _) T s₃
    have z₃ := place_log_eq_zero_lem m0 T s₄
    have h_step_5260 := place_log_eq_zero_lem P0 T s₅
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at z₁ z₂ z₃ h_step_5260
    simp only [hb, mul_add (InfinitePlace.mult _ : ℝ), mul_sub (InfinitePlace.mult _ : ℝ),
      mul_left_comm (InfinitePlace.mult _ : ℝ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    linear_combination D * z₁ - l' * z₂ - (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) *
        z₃ - (K + 1) * W * h_step_5260
  have h_step_7742 := Finset.sum_le_sum fun (v : InfinitePlace F) (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (κ₃ v) (v.mult.cast_nonneg (α := ℝ))
  have h_step_14609 := Finset.sum_le_sum fun w (_ : w ∈ T) => h_step_13537 w
  simp only [mul_add (InfinitePlace.mult _ : ℝ), mul_left_comm (InfinitePlace.mult _ : ℝ),
      Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h_step_7742
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 s₇,
    ← Finset.sum_subset s₆ fun w _ h => aux_sym_10285 w h] at h_step_14609
  have h₁ : 2 * (K * (D - l') + 4 * (K + 1) ^ 2) * J ≤ l' * (J / k) := by
    have : (2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) : ℝ) ≤ l' := by
      rw [← Nat.cast_sub h_step_54600]; exact_mod_cast hl
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this aux_sym_9461]
  have h₂ := mul_le_mul_of_nonneg_left (((le_div_iff₀' (by linarith)).1 U₄).trans
    (show _ ≤ 4 * (finrank ℚ F * (K * J)) by linarith)) (by positivity : (0 : ℝ) ≤ K + 1)
  have aux_sym_10016 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  rw [numberFieldPlaceLogDef_2, finsum_eq_sum_of_support_subset _ s₁]
  linarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) l'), mul_nonneg K0 aux_sym_10016,
      mul_nonneg K0 (mul_nonneg K0 aux_sym_10016),
    mul_le_mul_of_nonneg_left (aux_sym_6700 T) (by linarith : (0 : ℝ) ≤ D - l' + K + 2),
    mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ finrank ℚ F)]

end aux_sym_5167.AuxNs108
