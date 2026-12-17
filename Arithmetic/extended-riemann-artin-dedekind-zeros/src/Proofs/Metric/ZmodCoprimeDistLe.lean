module

public import Proofs.ZMod.ZmodNnreal5
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureZmodNnrealLe13
public import Proofs.Metric.ZmodDistExpLe3
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.AuxNs5463

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs


namespace ZmodCoprimeNs

theorem dist_le_lem_131 {w : aux_sym_9833.AuxNs1686} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : aux_sym_6129 b u ≤ aux_sym_6129 F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * aux_sym_2804 u * ε + ε ^ 2 - 2 * aux_sym_6129 u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ aux_sym_2804 u := by
    have h := aux_sym_10020.dist_lem_19 (u ⊞₂ v) F v F
    have h' := aux_sym_10020.dist_lem_19 u v 0 v
    rw [aux_sym_10020.aux_sym_3680, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ aux_sym_2804 u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (aux_sym_2804 u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := aux_sym_10020.dist_lem ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := aux_sym_10020.dist_lem ((u ⊞₂ v) ⊞₂ F) b
  have aux_sym_7858 := aux_sym_10020.aux_eq_lem_15214 b u
  have aux_sym_7635 := aux_sym_10020.aux_lem_27896 ((u ⊞₂ v) ⊞₂ F) b u
  have aux_sym_4725 := aux_sym_10020.aux_lem_27896 u (u ⊞₂ v) F
  have aux_sym_5959 := aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_5545 u v
  have c1 := aux_sym_10020.aux_sym_876 ((u ⊞₂ v) ⊞₂ F) u
  have c2 := aux_sym_10020.aux_sym_876 F u
  linarith

theorem aux_lem_22002 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : aux_sym_1797 → Box Q} (hX : AuxNs2909 X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : AuxNs2909 (aux_sym_352 (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have aux_sym_8036 : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (aux_sym_3104.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, aux_sym_8036⟩

theorem dist_le_of_log_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2) (hT : aux_sym_7357.auxDef_12108 sc) (hlo : 3 ≤ sc.lo)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : aux_sym_1797 → Box (e.aux_sym_4055 a Q)) (hX : AuxNs2909 X) (π : Pl) :
    dist ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π)))
      ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := (aux_iff_lem_1763.1 hX).1
  have hI := aux_lem_22002 (e := e) hX π
  have aux_sym_8976 : AuxNs2909 fun o => zmodDef_76 e a π (X o) :=
    aux_lem_24513 (aux_lem_18844 e h_step_26397 π) X hX
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hqa : e.aux_sym_4055 a Q (e.up π) = a * Q (e.up π) := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]
  have h_step_5671 : e.aux_sym_4055 a Q (e.lo π) = Q (e.lo π) / a := by simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.aux_sym_7862 P hP).1
    rcases (show a = 1 ∨ a = 2 by have := h_step_26397.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.aux_sym_4055 a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have h_step_17208 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log h_step_17208]; exact Real.exp_le_exp.2 (h_step_49029 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have h_step_40367 : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have aux_sym_1417 := aux_sym_7357.aux_sym_7504.aux_lem_13630 h_step_40367
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe h_step_17208.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : aux_sym_297 (fun o => aux_sym_1850 (fun o => zmodDef_76 e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * aux_sym_1850 (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, aux_sym_1850 (fun o => zmodDef_76 e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * aux_sym_1850 (fun o => X o (e.lo π)) o := by
      intro o
      have aux_sym_6589 : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq h_step_5671
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ h_step_26397.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (h_step_26397.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ aux_sym_6589
        omega
      simp only [aux_sym_1850, zmodDef_76, aux_sym_6449.auxDef_2378, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [AuxNs325.aux_eq_zero_lem_490 (fun o ho => ho (heq o))]
    linarith [sc.aux_sym_3445]
  exact AuxNs204.dist_le_of_zmod_coprime_lem w (h_step_42737 π) (J' (e.lo π)) h_step_26397.1 hcop (h_step_18364 _).1 hcard (h_step_18364 _) hI
    (fun L : ZMod (e.aux_sym_4055 a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) aux_sym_8976 hpr

end ZmodCoprimeNs

namespace ZmodCoprimeNs2

theorem aux_le_lem_2032 {T e d nu aux_sym_8261 h_step_24986 : ℝ} (h_step_47095 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (h_step_53406 : 0 ≤ nu) (h_step_13830 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (h_step_55475 : 0 ≤ aux_sym_8261)
    (h_step_48919 : aux_sym_8261 ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * aux_sym_8261) ≤ h_step_24986) (aux_sym_6653 : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * h_step_24986) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_1417 : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_23329 : 2 * T ≤ T ^ 2 := by nlinarith
  have h_step_38602 : nu ≤ T := by
    rw [← Real.sqrt_sq h_step_53406, ← Real.sqrt_sq aux_sym_4786.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_step_56168 : aux_sym_8261 ≤ T := by
    rw [← Real.sqrt_sq h_step_55475, ← Real.sqrt_sq aux_sym_4786.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_step_50953 : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg aux_sym_4786.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ aux_sym_9572
    nlinarith
  have h_step_16774 : (2700 : ℝ) ≤ T ^ 17 := h_step_47095.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have h_step_9279 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_16774 (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have aux_sym_5488 : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left h_step_38602 (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left h_step_56168 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_53920 : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq aux_sym_6653, ← Real.sqrt_sq (inv_pos.2 aux_sym_4786).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact h_step_53920.trans hTi

end ZmodCoprimeNs2

theorem dist_le_of_log_nnreal_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_43816] {e : aux_sym_6449 Pl h_step_43816 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (aux_sym_2090 : a ≤ 2)
    (hT : aux_sym_7357.auxDef_12108 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J)
    (h_step_26816 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 a Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : aux_sym_1797 → Box (e.aux_sym_4055 a Q)) (hX : AuxNs2909 X) (π : Pl) :
    dist (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π)) ⊞₂
          (h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o))) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π)))
      (((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π))) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))) ≤ aux_sym_7357.aux_decl_302 sc 1 := by

  classical
  have h_step_18364 : ∀ α, AuxNs2909 fun o => X o α := (aux_iff_lem_1763.1 hX).1
  have hI := ZmodCoprimeNs.aux_lem_22002 (e := e) hX π
  have h_step_33142 : Loc (fun o => X o (e.up π)) := (h_step_18364 _).1
  have aux_sym_8976 : AuxNs2909 fun o => zmodDef_76 e a π (X o) := aux_lem_24513 (aux_lem_18844 e h_step_26397 π) X hX
  have h_step_10444 : aux_sym_34 (fun o => X o (e.up π)) ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toAuxStruct96.toAuxStruct302.fix _ (h_step_18364 _)
  have h_step_32843 : aux_sym_34 (fun o => X o (e.lo π)) ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toAuxStruct96.toAuxStruct302.fix _ (h_step_18364 _)
  have h_step_45041 : AuxNs3846 ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π))) :=
    aux_lem_25551 w.A.prod ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.mean _ (h_step_18364 _))
  have h_step_10659 : aux_sym_34 (fun o => X o (e.up π)) (aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))) := aux_sym_9660 h_step_33142
  have hb := aux_sym_4366.aux_eq_lem_10659 hI h_step_45041 h_step_32843 h_step_10659 h_step_10444
  have h_step_36103 := (dist_eq_lem_62 hI h_step_45041 h_step_32843 h_step_10659 h_step_10444).2
  have h_step_32956 := (dist_eq_lem_62 hI h_step_45041 h_step_32843 h_step_10444 h_step_10659).2
  have h_step_1146 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h_step_38948) (Nat.cast_nonneg _))
      (h_step_26816 π)
  have h_step_42453 := ZmodCoprimeNs.dist_le_of_log_nnreal_lem h_step_26397 aux_sym_2090 hT hlo h_step_49029 J' h_step_42737 X hX π
  have hip := ZmodDistNs2.le_of_log_nnreal_lem_6 h_step_26397 aux_sym_2090 hT hlo h_step_1146 h_step_49029 J' h_step_42737 X hX π
  have hsq := ZmodCoprimeNs.dist_le_lem_131 ((J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.up π)))
    ((h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e a π (X o)))
    ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π)))
    (aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))) h_step_42453 hb.le
  rw [← h_step_36103, aux_sym_10020.aux_sym_7494 (aux_sym_9505 w.A.toAuxStruct53 (fun o => X o (e.up π))), h_step_32956, aux_sym_10020.aux_sym_7494
    ((J' (e.lo π)).toAuxStruct96.toAuxStruct302.Y (fun o => X o (e.lo π)))] at hsq
  have h_step_13830 := aux_sym_7357.AuxNs2771.le_of_zmod_lem_71 hT (J' (e.up π)) (h_step_18364 (e.up π))
  have h_step_48919 := aux_sym_7357.AuxNs2771.le_of_zmod_lem_71 hT (h_step_42737 π) aux_sym_8976
  have h_step_12844 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact ZmodCoprimeNs2.aux_le_lem_2032 h_step_12844 sc.aux_sym_1729.le hT.2.2 (aux_sym_6881 _) h_step_13830 (aux_sym_6881 _) h_step_48919 hip dist_nonneg hsq

end aux_sym_10207.aux_sym_5838.AuxNs6233.AuxNs5463
