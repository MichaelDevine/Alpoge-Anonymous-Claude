module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem zmod_dist_le_of_log_lem_3 (h_step_37396 : θ ≤ 1) (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_1093 : w.AuxNs3805 sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_14937 : w.AuxNs3805 sc Q₂ (fun m μ => min (a m μ) θ)) {h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)} (h_step_6966 : ZmodNnrealStruct h_step_49150)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 1 (h_step_49150.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X'))
      (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') ≤ aux_decl_302 sc 2 := by
  classical
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_55426 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_3981 : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_27720 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => AuxNs2909.aux_decl_90 (E' := fun o => (V o).2) hV
  let aux_sym_6838 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (h_step_49150.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let aux_sym_3129 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (h_step_49150.toAuxStruct302.aux_sym_254 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_step_42453 : aux_sym_7087 aux_sym_6838 aux_sym_3129 (aux_decl_302 sc 2) := by
    intro V hV
    have aux_sym_8118 : AuxNs2909 fun o => (V o).1 := hf2 V hV
    have aux_sym_3777 : AuxNs2909 fun o => (V o).2 := AuxNs2909.snd (E := fun o => (V o).1) hV
    have h_step_43708 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [aux_sym_3777.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log h_step_27720 (h_step_55426.trans h_step_3981)
        _ ≤ _ := h_step_49029
    have key := dist_le_of_zmod_log_lem_8 (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) h_step_37396 hQ h_step_49029 hT h_step_1093
      hQ₂ h_step_24580 h_step_14937 h_step_6966 (β := fun o => (V o).2) aux_sym_3777.1 aux_sym_3777 h_step_43708 aux_sym_8118 (AuxNs2909.aux_lem_150 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have aux_sym_6589 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right aux_sym_6589 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_step_45126 : aux_sym_76 (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [aux_sym_76]
    rw [h_step_45126] at key
    exact key
  have h1 := aux_sym_7087.aux_sym_314 1 Prod.fst Prod.snd h_step_42453 (aux_sym_352 Z X') h_step_24688
  have hx : aux_sym_34 Z (h_step_49150.Y Z) := h_step_49150.fix Z aux_sym_5944
  have hx' : aux_sym_34 X' (θ • aux_sym_9505 w.A.toAuxStruct53 X') := AuxStruct302.of_nnreal_lem_370 (w := w) θ X' hX'
  have h2 := eq_of_nnreal_lem_395 (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) aux_sym_3129 (aux_sym_352 Z X') h_step_24688 hI
    hx hx' (h_step_49150.mean Z aux_sym_5944) (AuxStruct302.eq_zero_of_nnreal_lem_8 (w := w) θ X' hX') rfl
  have e1 : (aux_sym_314 1 Prod.fst Prod.snd aux_sym_6838).Y (aux_sym_352 Z X') =
      aux_sym_23 w.A.toAuxStruct53 1 (h_step_49150.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') := rfl
  have e2 : aux_sym_3129.Y (aux_sym_352 Z X') = h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end aux_sym_10207.aux_sym_7357.AuxNs3855
