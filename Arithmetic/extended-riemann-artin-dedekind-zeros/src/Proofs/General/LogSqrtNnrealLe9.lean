module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.DistLogSqrtEq
public import Proofs.ZMod.ZmodLogSqrtLe4
public import Proofs.Metric.ZmodDistNnrealEq4
public import Proofs.ZMod.ZmodLogSqrt4
public import Proofs.ZMod.ZmodLogSqrt

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

theorem aux_le_lem_5653 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 7 * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_24143 : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) h_step_24143 (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsplit : aux_sym_7357.aux_decl_302 sc 2 = aux_sym_7357.aux_decl_302 sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h3 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos aux_sym_4786 _
  rw [hsplit]
  calc 7 * (aux_sym_7357.aux_decl_302 sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = aux_sym_7357.aux_decl_302 sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ aux_sym_7357.aux_decl_302 sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = aux_sym_7357.aux_decl_302 sc 3 := mul_one _

theorem aux_eq_lem_7854 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.auxDef_439 (zmodDef_292 b c) = zmodDef_292 (e.auxDef_439 b) (e.auxDef_439 c) := by
  funext α
  by_cases h : e.auxDef_6190 α <;> simp [aux_sym_6449.auxDef_439, zmodDef_292, h]

theorem aux_lem_23673 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have h_step_55675 : act = act' := funext fun b => funext fun c => he b c
  subst h_step_55675
  exact h

theorem sqrt_card_of_log_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)]
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2) (hT : aux_sym_7357.auxDef_12108 sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn)
    (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_14738 : ∀ α, Real.log (e.aux_sym_4055 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (aux_sym_7489 R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (h_step_20908 : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : AuxStruct302 w (Box q)) {d e₁ : ℝ}
    (hle : Le zmodDef_292 (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t aux_sym_7489 fun v =>
        aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)) Z d)
    (h_step_42453 : aux_sym_7087 (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 h_step_26397 wi)
        (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t aux_sym_7489 fun v =>
          aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (h_step_20908 α).toAuxStruct96.toAuxStruct302)))
        (aux_sym_7421 e h_step_26397 (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)) e₁) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)
      (aux_sym_314 1 e.auxDef_439 e.aux_sym_1769 (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z)))
      (d + 2 * e₁ + aux_sym_7357.aux_decl_302 sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_11397
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X h_step_34477 => ?_⟩
    have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (aux_sym_1069.aux_lem_17925 h_step_34477 ((Equiv.ofBijective _ (aux_bijective_lem_29 e h_step_26397 wi)).prodCongr
        (Equiv.ofBijective _ (aux_bijective_lem_29 e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (h_step_42453 A ((aux_sym_3104 (E := A) (E' := X)).1 h_step_34477).1)
    have h3 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have aux_sym_9449 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have aux_sym_1386 : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have aux_sym_4153 : 0 < a := ha.1
    have h1 := of_nnreal_lem_107 (aux_lem_9056 (aux_lem_28672 (aux_lem_17874 hle
      (Equiv.ofBijective _ (aux_bijective_lem_29 e h_step_26397 wi))) (e.aux_lem_5235 ha wi)) h_step_42453) 1 (e.aux_sym_9978 a wi)
    have hn2 : aux_sym_7087 (add (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_256 : AuxStruct302 w (Box (e.aux_sym_4055 a q))))
        (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z))
        (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z)) 0 := by
      intro X _
      simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_sym_3680, aux_sym_7494]
    have h2 := aux_lem_32163 (aux_lem_278 (aux_lem_359 ha h_step_26397 aux_sym_2090 hT hσ hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 h_step_26816 hQ h_step_49029 J' h_step_42737)
      (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi) Z)) hn2
    have h4 := ZmodLogNs4.sqrt_card_of_log_lem_5 ha h_step_26397 aux_sym_2090 hT hσ hQ h_step_49029 h_step_14738 wi J' h_step_42737 (aux_lem_6171 h1 h2)
    have h5 := of_nnreal_lem_25 h4 h4.1 1 e.auxDef_439 e.auxDef_439 (fun u v => zmodDef_292 v u)
      (fun u => (aux_bijective_lem_11 (Q := e.aux_sym_4055 a Q) u).1) (fun b c => by
        rw [ZmodDistNs9.aux_eq_lem_8057, aux_eq_lem_7854])
    have aux_sym_10106 := aux_lem_9056 h5
      (sqrt_card_of_log_lem_2 ha h_step_26397 aux_sym_2090 hT hlo hσ hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 h_step_26816 hQ h_step_49029 J' h_step_42737)
    have h_step_21241 := aux_lem_23673 (act' := zmodDef_292) (aux_lem_6171 aux_sym_10106
      (sqrt_card_of_log_lem_9 ha h_step_26397 aux_sym_2090 hT hσ hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 h_step_26816 hQ h_step_49029 J' h_step_42737 Z))
      (fun b c => aux_eq_lem_4292 e aux_sym_4153 (fun π => aux_sym_1386 _) b c)
    have h_step_256 := of_nnreal_lem_25 h_step_21241 (fun c => aux_bijective_lem_11 c) 1 e.aux_sym_1769 e.aux_sym_1769 (fun u v => zmodDef_292 v u)
      (fun u => (aux_bijective_lem_11 (Q := e.aux_sym_4055 a Q) u).1) (fun b c => aux_eq_lem_1051 e b c)
    have h_step_11541 := aux_lem_9056 (of_nnreal_lem_453 h_step_256 1)
      (sqrt_card_of_log_lem_4 ha h_step_26397 aux_sym_2090 hT hσ hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 h_step_26816 hQ h_step_49029 J' h_step_42737)
    refine aux_lem_29511 h_step_11541 ?_
    have h_step_42103 := mul_le_mul_of_nonneg_right (aux_le_lem_5653 hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have aux_sym_9449 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end aux_sym_10207.aux_sym_5838.AuxNs6233
