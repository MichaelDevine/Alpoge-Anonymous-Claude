module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Metric.DistNnrealFinsetEq9
public import Proofs.General.LogNnrealCardLe2

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

private theorem aux_le_lem_3949 {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.aux_sym_4055 a Q α ≤ 2 * Q α := by
  unfold aux_sym_6449.aux_sym_4055
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem log_card_le_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem aux_le_lem_3704 {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    aux_sym_2300 x T ≤ aux_sym_2300 x' T := by
  unfold aux_sym_2300
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem sqrt_card_of_log_lem_9 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2)
    (hT : aux_sym_7357.auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π))) (Z : AuxStruct302 w (Box q)) :
    Le (fun b c => auxDef_2243 e 1 (fun π => -auxDef_8226 e a b c π) b)
      (nnreal_aux 1 e.auxDef_439 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (nnreal_aux 1 e.auxDef_439 (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z)))
      (aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have aux_sym_4153 : 1 ≤ a := ha.1
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_1107 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ aux_sym_9572 (by norm_num)
  refine ⟨fun d => ?_, fun A X h_step_34477 => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => auxDef_2243 e 1 (fun π => auxDef_8226 e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [aux_eq_lem_1551, ZmodDistNs9.aux_eq_lem_7698]
      convert ZmodDistNs9.aux_eq_lem_6382 e b using 2
      funext π
      simp
    · simp only [aux_eq_lem_1551, ZmodDistNs9.aux_eq_lem_7698]
      convert ZmodDistNs9.aux_eq_lem_6382 e b using 2
      funext π
      simp
  ·
    have h_step_26114 : ∀ π, sc.T ^ 10 ≤ (e.aux_sym_4055 a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.aux_sym_4055 a Q (e.lo π) = Q (e.lo π) / a := by simp [aux_sym_6449.aux_sym_4055, ZmodDistNs9.aux_eq_lem_2841]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast aux_sym_4153
      rw [hq, Nat.cast_div (h_step_26397.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have h_step_35330 : ∀ π, 4 ≤ e.aux_sym_4055 a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.aux_sym_4055 a Q (e.lo π) := by linarith [h_step_26114 π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
    have h_step_31128 : 0 ≤ sc.τ := sc.aux_sym_3445.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h_step_14050 : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
        exact (div_le_self he0 aux_sym_9572).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.fld_2523.trans ((pow_le_of_le_one (by positivity) (h_step_14050.trans (by norm_num)) (by norm_num)).trans h_step_14050)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * aux_sym_2300 (2 * (1 / (e.aux_sym_4055 a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have aux_sym_7333 : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.aux_sym_4055 a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ aux_sym_7333 (h_step_26114 π)
      have := aux_le_lem_3704 (x := 2 * (1 / (e.aux_sym_4055 a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' aux_sym_4786.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, h_step_36641, h_step_49867, h_step_50446, -⟩ := aux_le_lem_4108 sc hT
    have h_step_10138 : (Fintype.card σ : ℝ) ≤ y := hσ.trans h_step_50446
    have h_step_6634 : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have h_step_17208 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) h_step_17208.ne']
      have aux_sym_7560 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [h_step_49029 α]
    have h_step_3981 : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have h_step_14570 : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (h_step_6634 α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (aux_sym_352 (fun o => e.auxDef_439 (A o)) (fun o => e.auxDef_439 (X o))) ≤ sc.G := by
      have hloc : Loc (aux_sym_352 (fun o => e.auxDef_439 (A o)) (fun o => e.auxDef_439 (X o))) :=
        AuxNs325.aux_sym_9630 h_step_34477.1 h_step_34477.1 (fun c _ => (e.auxDef_439 c.1, e.auxDef_439 c.2))
      refine (log_card_le_lem_38 hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := log_card_le_lem_48 (e.aux_sym_4055 a Q) (1 + y) (h_step_14570 _ (fun α => aux_le_lem_3949 e aux_sym_2090 Q α))
      have h2 := log_card_le_lem_48 (e.aux_sym_4055 a q) (1 + y)
        (h_step_14570 _ (fun α => (aux_le_lem_3949 e aux_sym_2090 q α).trans (by have := h_step_3981 α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have h_step_26300 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have h_step_16830 : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← h_step_49867, h_step_16830]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.aux_sym_10381]
    obtain ⟨-, hd⟩ := dist_card_le_of_nnreal_lem_2 e J' (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z)) aux_sym_4153
      (A := A) (X := X) h_step_34477 h_step_35330 hδ hH Finset.univ
    have h_step_55675 : (fun o => finsetDef_239 e a Finset.univ (A o) (X o)) =
        fun o => auxDef_2243 e 1 (fun π => -auxDef_8226 e a (A o) (X o) π) (A o) :=
      funext fun o => finset_eq_lem_149 e a (A o) (X o)
    rw [h_step_55675, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => ZmodDistNs9.aux_eq_lem_1217 e h)
    exact hd.trans (aux_le_lem_4966 sc hT hPl Fintype.card_pos hσ)

end aux_sym_10207.aux_sym_5838.AuxNs6233
