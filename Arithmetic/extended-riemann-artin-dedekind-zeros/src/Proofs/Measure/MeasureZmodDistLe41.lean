module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_le_of_exp_lem_17 {T x : ℝ} (hT : 1 ≤ T)
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have aux_sym_4786 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := aux_sym_7415

theorem log_le_lem_96 {T : ℝ} (hT : 4 ≤ T)
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_38262 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4735 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_25955 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le aux_sym_4735 h_step_53901
  have h_step_49614 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log aux_sym_2439).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_step_38262
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_step_6071, h_step_18382⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_step_50756, h_step_52998⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_step_25955 h_step_53901 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_step_6071 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_step_4984 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_step_53901).trans h_step_18382
  have h_step_2166 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_step_53901
  have h_step_17208 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_step_4984
  have h_step_11541 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_49834 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_step_11541 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_step_17208, by exact_mod_cast (lt_of_lt_of_le h_step_17208 (h_step_2166.trans h_step_50756)), ?_, h_step_50756,
    log_le_of_exp_lem_17 aux_sym_9572 aux_sym_7415 h_step_4984 h_step_49834, log_le_of_exp_lem_17 aux_sym_9572 aux_sym_7415 (h_step_4984.trans (h_step_2166.trans h_step_50756)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_step_49614 (by positivity)).trans h_step_18382

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_dist_le_lem_9 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_50171 : ZmodDistLogStruct2 w sc q p} (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 2 (h_step_50171.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
        (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X'))
      (h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') ≤ aux_sym_7357.aux_decl_302 sc 2 := by
  classical
  have h_step_42247 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T := by linarith
  have h_step_27044 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_step_17208, h_step_11263, h_step_3981, h_step_46730, ⟨h_step_18382, h_step_6071⟩, ⟨h_step_50756, h_step_52998⟩⟩ :=
    log_le_lem_96 aux_sym_2708 H.aux_sym_7415 h_step_27044 H.aux_sym_1981
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  have h_step_52436 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.aux_sym_8401 p H.aux_sym_3831.1 H.tiles.1 h_step_52436
  have J : w.AuxNs3805 sc Q p := (hsup.1 Q h_step_18382 h_step_6071).some
  have J₂ : w.AuxNs3805 sc Q₂ p := (hsup.1 Q₂ h_step_50756 h_step_52998).some
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)).trans H.qq
  have h_step_55426 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)).trans hq
  have h_step_43537 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)).trans h_step_3981
  have h_step_27720 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V →
      AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => AuxNs2909.aux_decl_90 (E' := fun o => (V o).2) hV
  let aux_sym_6838 : AuxStruct302 w (ZMod q × ZMod q') :=
    nnreal_aux lam Prod.snd (h_step_50171.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let aux_sym_3129 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux lam Prod.snd (h_step_50171.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_step_42453 : aux_sym_7087 aux_sym_6838 aux_sym_3129 (aux_sym_7357.aux_decl_302 sc 2) := by
    intro V hV
    have aux_sym_8118 : AuxNs2909 fun o => (V o).1 := hf2 V hV
    have aux_sym_3777 : AuxNs2909 fun o => (V o).2 := AuxNs2909.snd (E := fun o => (V o).1) hV
    have key := aux_sym_7357.dist_le_of_zmod_log_lem_8 (a := p) (θ := lam) H.aux_sym_6990 H.aux_sym_1290 h_step_3981 h_step_6071 H.aux_sym_4140 J h_step_46730 h_step_52998 J₂ h_step_35904
      (β := fun o => (V o).2) aux_sym_3777.1 aux_sym_3777
      (by
        rw [aux_sym_3777.H, ZMod.card]
        exact (Real.log_le_log h_step_27720 (h_step_55426.trans h_step_43537)).trans h_step_6071)
      aux_sym_8118 (AuxNs2909.aux_lem_150 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have aux_sym_6589 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right aux_sym_6589 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_step_45126 : aux_sym_76 (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [aux_sym_76, sub_eq_add_neg]
    rw [h_step_45126] at key
    exact key
  have h1 := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd h_step_42453 (aux_sym_352 Z X') h_step_24688
  have hx : aux_sym_34 Z (h_step_50171.Y Z) := h_step_50171.fix Z aux_sym_5944
  have hx' : aux_sym_34 X' (lam • aux_sym_9505 w.A.toAuxStruct53 X') := AuxStruct302.of_nnreal_lem_370 (w := w) lam X' hX'
  have h2 := eq_of_nnreal_lem_395 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) aux_sym_3129 (aux_sym_352 Z X')
    h_step_24688 hI hx hx' (h_step_50171.mean Z aux_sym_5944) (AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) lam X' hX') rfl
  have e1 : (aux_sym_314 2 Prod.fst Prod.snd aux_sym_6838).Y (aux_sym_352 Z X') =
      aux_sym_23 w.A.toAuxStruct53 2 (h_step_50171.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
        (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') := rfl
  have e2 : aux_sym_3129.Y (aux_sym_352 Z X') = h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
