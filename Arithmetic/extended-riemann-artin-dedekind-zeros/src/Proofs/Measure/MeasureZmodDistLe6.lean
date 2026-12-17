module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.General.LogLe70
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureDistLogLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs4868

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem aux_sym_216 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (h_step_49552 : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (h_step_41636 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (aux_sym_5417 : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.AuxNs3805 sc Q a) {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q' a} (hζ : ZmodNnrealStruct ζ) (hζ' : ZmodNnrealStruct ζ')
    {P : aux_sym_1797 → Γ} {X : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} {B₁ B' : aux_sym_1797 → ZMod Q}
    (h_step_32515 : AuxNs2909 (aux_sym_352 P X')) (h_step_36681 : AuxNs2909 X) (h_step_18364 : auxDef_10189 X (aux_sym_352 P X'))
    (h_step_14309 : AuxNs2909 B₁) (h_step_41601 : Indep B₁ (aux_sym_352 P X')) (h_step_38018 : AuxNs2909 B') (h_step_19327 : Indep B' (aux_sym_352 P X'))
    (hU : aux_sym_76 B₁ (aux_sym_1850 X) = aux_sym_76 B' (aux_sym_1850 X'))
    (hδ : dist (aux_sym_9505 w.A.toAuxStruct53 B₁ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 P)
      (aux_sym_9505 w.A.toAuxStruct53 B' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 P) ≤ δ) :
    dist (ζ.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 P) (ζ'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toAuxStruct53 with hW
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : AuxNs2909 P := aux_sym_1069.aux_sym_9113 h_step_32515
  have hX' : AuxNs2909 X' := aux_sym_1069.aux_sym_10511 h_step_32515
  have h_step_51240 : Indep P X' := ((aux_sym_3104).1 h_step_32515).2.2
  have h_step_6067 : AuxNs2909 fun o => (B₁ o, X o) :=
    (aux_sym_3104).2 ⟨h_step_14309, h_step_36681, Indep.mono h_step_41601 (aux_sym_1069.aux_lem_22342 _) h_step_18364⟩
  have h_step_7174 : AuxNs2909 fun o => (B' o, X' o) :=
    (aux_sym_3104).2 ⟨h_step_38018, hX', Indep.mono h_step_19327 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 P X')⟩
  have h1 := ζ.cell Q hQ h_step_41636 J B₁ X h_step_6067
  have h2 := ζ'.cell Q hQ' h_step_41636 J B' X' h_step_7174
  rw [hU] at h1
  set U : aux_sym_1797 → ZMod Q := aux_sym_76 B' (aux_sym_1850 X') with h_step_35600
  have h_step_22543 : auxDef_10189 U (aux_sym_352 B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, aux_sym_76, aux_sym_1850, h1, h2]
  have h_step_49084 : Indep B' X' := ((aux_sym_3104).1 h_step_7174).2.2
  have h_step_27764 : AuxNs2909 U :=
    (Indep.aux_sym_4519 h_step_38018 h_step_49084 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have h_step_8033 : Indep (aux_sym_352 B' X') P := by
    have h0 : Indep B' (aux_sym_352 X' P) := Indep.mono h_step_19327 (aux_sym_1069.aux_lem_22342 _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [aux_sym_352, h1, h2])
    exact (Indep.aux_lem_58 h0 h_step_51240.symm).1
  have h_step_7259 : Indep U P := Indep.mono h_step_8033 h_step_22543 (aux_sym_1069.aux_lem_22342 _)
  have h_step_7272 : Indep B₁ P := Indep.mono h_step_41601 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 P X')
  have h_step_55531 : Indep B' P := Indep.mono h_step_19327 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 P X')
  have h_step_23134 : Indep X B₁ := Indep.mono h_step_41601.symm h_step_18364 (aux_sym_1069.aux_lem_22342 _)
  have h_step_46562 : Indep X' B' := h_step_49084.symm
  have h_step_31945 : aux_sym_34 (aux_sym_352 P X') (ζ.Y X) := aux_lem_28815 h_step_18364 (ζ.fix X h_step_36681)
  have aux_sym_6520 : aux_sym_34 P (aux_sym_9505 W P) := aux_sym_9660 hP.1
  have h_step_38195 : aux_sym_34 (aux_sym_352 P X') (aux_sym_9505 W P) := aux_lem_28815 (aux_sym_1069.aux_sym_10186 P X') aux_sym_6520
  have h_step_11648 : aux_sym_34 (aux_sym_352 P X') (ζ'.Y X') := aux_lem_28815 (aux_sym_1069.aux_sym_2975 P X') (ζ'.fix X' hX')
  have h_step_38930 : aux_sym_34 B₁ (aux_sym_9505 W B₁) := aux_sym_9660 h_step_14309.1
  have h_step_29050 : aux_sym_34 B' (aux_sym_9505 W B') := aux_sym_9660 h_step_38018.1
  have h_step_55667 : aux_sym_34 (aux_sym_352 B' X') (J.Y U) := aux_lem_28815 h_step_22543 (J.fix U h_step_27764)
  have h_step_48099 : aux_sym_34 (aux_sym_352 B' X') (aux_sym_9505 W B') := aux_lem_28815 (aux_sym_1069.aux_sym_10186 B' X') h_step_29050
  have h_step_2934 : (ζ.Y X).aux_sym_181 = 0 := ζ.mean X h_step_36681
  have h_step_32487 : (ζ'.Y X').aux_sym_181 = 0 := ζ'.mean X' hX'
  have h_step_20234 : (J.Y U).aux_sym_181 = 0 := J.mean U h_step_27764
  have mZ : (aux_sym_9505 W P).aux_sym_181 = 0 := aux_eq_zero_lem_1193 P hP.1
  have h_step_20823 : (aux_sym_9505 W B').aux_sym_181 = 0 := aux_eq_zero_lem_1193 B' h_step_38018.1
  have nN : ∀ y : w.A.M.F, y.aux_sym_181 = 0 → AuxNs3846 y := fun y h => aux_lem_17726 h
  have h_step_7289 : ∀ x y : w.A.M.F, (x ⊞₂ y).aux_sym_181 = x.aux_sym_181 + y.aux_sym_181 := fun x y => aux_sym_6440.aux_eq_lem_2289 x y
  have h_step_42228 := nN _ h_step_2934
  have h_step_46310 := nN _ h_step_32487
  have h_step_56065 := nN _ h_step_20234
  have iZ := nN _ mZ
  have iB' := nN _ h_step_20823
  have aux_sym_7635 : AuxNs3846 (ζ.Y X ⊞₂ aux_sym_9505 W P) := nN _ (by rw [h_step_7289, h_step_2934, mZ]; ring)
  have aux_sym_4725 : AuxNs3846 (ζ'.Y X' ⊞₂ aux_sym_9505 W P) := nN _ (by rw [h_step_7289, h_step_32487, mZ]; ring)
  have aux_sym_8488 : AuxNs3846 ((ζ.Y X ⊞₂ aux_sym_9505 W P) ⊞₂ (ζ'.Y X' ⊞₂ aux_sym_9505 W P)) :=
    nN _ (by rw [h_step_7289, h_step_7289, h_step_7289, h_step_2934, h_step_32487, mZ]; ring)
  have h_step_20550 : AuxNs3846 (J.Y U ⊞₂ aux_sym_9505 W B') := nN _ (by rw [h_step_7289, h_step_20234, h_step_20823]; ring)
  have h_step_51357 : AuxNs3846 (J.Y U ⊞₂ 0) := by rw [aux_sym_4274]; exact h_step_56065
  have i0 : AuxNs3846 (0 : w.A.M.F) := nN _ (by rw [aux_sym_6440.aux_sym_8397])
  have h_step_22383 : Indep (aux_sym_352 P X') B₁ := h_step_41601.symm
  have h_step_31434 : Indep (aux_sym_352 P X') B' := h_step_19327.symm
  have aux_sym_10678 := dist_eq_lem_155 (W := W) h_step_22383 aux_sym_7635 aux_sym_4725 aux_sym_8488 (AuxNs5947.aux_sym_459 h_step_31945 h_step_38195) (AuxNs5947.aux_sym_459 h_step_11648 h_step_38195) h_step_38930 h_step_38930
  have N2 := (dist_eq_lem_155 (W := W) h_step_22383 h_step_42228 iZ aux_sym_7635 h_step_31945 h_step_38195 h_step_38930 (AuxNs423.aux_sym_10174 B₁)).2.2
  have aux_sym_5246 := dist_eq_lem_155 (W := W) h_step_8033 h_step_56065 iB' h_step_20550 h_step_55667 h_step_48099 (AuxNs423.aux_sym_10174 P) aux_sym_6520
  have aux_sym_7669 := (dist_eq_lem_155 (W := W) h_step_31434 h_step_46310 iZ aux_sym_4725 h_step_11648 h_step_38195 h_step_29050 (AuxNs423.aux_sym_10174 B')).2.2
  have aux_sym_5841 := (dist_eq_lem_155 (W := W) h_step_31434 h_step_46310 iZ aux_sym_4725 h_step_11648 h_step_38195 (AuxNs423.aux_sym_10174 B') h_step_29050).2.2
  have aux_sym_9904 := (dist_eq_lem_155 (W := W) h_step_22383 h_step_46310 iZ aux_sym_4725 h_step_11648 h_step_38195 (AuxNs423.aux_sym_10174 B₁) h_step_38930).2.2
  have aux_sym_10289 := (dist_eq_lem_155 (W := W) h_step_7259 h_step_56065 i0 h_step_51357 (J.fix U h_step_27764) (AuxNs423.aux_sym_10174 U) (AuxNs423.aux_sym_10174 P) aux_sym_6520).2.1
  simp only [aux_sym_4274, aux_sym_3680] at N2 aux_sym_5246 aux_sym_7669 aux_sym_5841 aux_sym_9904 aux_sym_10289
  rw [dist_self] at aux_sym_10678
  have h_step_55576 : aux_sym_6129 (J.Y U) (aux_sym_9505 W P) = 0 := by rw [aux_sym_10289, aux_eq_zero_lem_1076, aux_eq_zero_lem_235]; ring
  have h_step_6228 : aux_sym_6129 (J.Y U) (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P) = aux_sym_6129 (J.Y U) (aux_sym_9505 W B') := by
    rw [aux_sym_5246.2.1, aux_eq_zero_lem_1076]; ring
  have h_step_6023 := J.le_of_nnreal_lem_24 w h_step_27764
  have h_step_45966 := J.aux_sym_9458 w h_step_27764
  have h_step_20110 := hζ.aux_sym_9005 X h_step_36681
  have h_step_51565 := hζ'.aux_sym_9005 X' hX'
  have h_step_53039 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
  have h_step_46750 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have h_step_49918 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : aux_sym_2804 (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (aux_sym_6881 _) h_step_45966 2
    rw [mul_pow, Real.sq_sqrt aux_sym_4786.le] at this
    linarith
  have h_step_15334 : aux_sym_2804 (J.Y U) ≤ 2 * √(2 * sc.T) := h_step_45966.trans h_step_46750
  have h_step_25022 : aux_sym_2804 (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : aux_sym_2804 (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_step_49918]
      have a1 := abs_le.1 h_step_6023
      have a2 := abs_le.1 h_step_20110
      linarith
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 this
  have h_step_595 : aux_sym_2804 (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : aux_sym_2804 (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_step_49918]
      have a1 := abs_le.1 h_step_6023
      have a2 := abs_le.1 h_step_51565
      linarith
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 this
  have hn1 : |aux_sym_2804 (J.Y U) ^ 2 - aux_sym_2804 (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_step_6023
    have a2 := abs_le.1 h_step_20110
    have h_step_44630 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_44630]
    constructor <;> linarith
  have hn2 : |aux_sym_2804 (J.Y U) ^ 2 - aux_sym_2804 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_step_6023
    have a2 := abs_le.1 h_step_51565
    have h_step_44630 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_44630]
    constructor <;> linarith
  have h_step_5900 : ∀ V : aux_sym_1797 → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 hV).trans (by rw [ZMod.card]; linarith)
  have aux_sym_6736 := aux_sym_10207.AuxNs204.sqrt_le_of_dist_lem W h_step_14309.1 h_step_36681.1 h_step_23134 h_step_20234 h_step_2934 h_step_42228 (ζ.fix X h_step_36681) (h_step_5900 B₁ h_step_14309.1) h_step_15334 h_step_25022 h1 hn1
  have aux_sym_7689 := aux_sym_10207.AuxNs204.sqrt_le_of_dist_lem W h_step_38018.1 hX'.1 h_step_46562 h_step_20234 h_step_32487 h_step_46310 (ζ'.fix X' hX') (h_step_5900 B' h_step_38018.1) h_step_15334 h_step_595
    h2 hn2
  have h_step_48029 := (aux_sym_9780 (W := W) h_step_7272).1
  have h_step_50296 := (aux_sym_9780 (W := W) h_step_55531).1
  have h_step_52159 : AuxNs2909 (aux_sym_352 B' P) := (aux_sym_3104).2 ⟨h_step_38018, hP, h_step_55531⟩
  have h_step_18180 : AuxNs2909 (aux_sym_352 B₁ P) := (aux_sym_3104).2 ⟨h_step_14309, hP, h_step_7272⟩
  have h_step_28705 : ∀ V : aux_sym_1797 → ZMod Q, Loc (aux_sym_352 V P) → aux_sym_2804 (aux_sym_9505 W (aux_sym_352 V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (aux_sym_6881 _) aux_sym_4786.le, aux_eq_lem_12804 hV]
    exact (aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 hV).trans aux_sym_5417
  have h_step_26046 : aux_sym_2804 (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P) ≤ √sc.T := by rw [← h_step_48029]; exact h_step_28705 B₁ h_step_18180.1
  have h_step_40366 : aux_sym_2804 (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P) ≤ √sc.T := by rw [← h_step_50296]; exact h_step_28705 B' h_step_52159.1
  have h_step_43148 := dist_le_lem_71 (J.Y U) (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P) (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P)
  have hΔ : aux_sym_6129 (J.Y U) (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P) - aux_sym_6129 (J.Y U) (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * aux_sym_2804 (J.Y U) + aux_sym_2804 (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P) + aux_sym_2804 (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P) ≤ 6 * √sc.T := by
      linarith
    have h_step_41598 : 0 ≤ 2 * aux_sym_2804 (J.Y U) + aux_sym_2804 (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P) + aux_sym_2804 (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P) := by
      have := aux_sym_6881 (J.Y U)
      have := aux_sym_6881 (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P)
      have := aux_sym_6881 (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P)
      linarith
    exact h_step_43148.trans (mul_le_mul hδ hfac h_step_41598 aux_sym_6035)
  have hreg := dist_le_lem_239 (J.Y U) (aux_sym_9505 W B₁) (aux_sym_9505 W P)
  have h_step_31801 := abs_le.1 aux_sym_6736
  have h_step_47094 := abs_le.1 aux_sym_7689
  have aux_sym_4352 : dist ((J.Y U ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) (J.Y U ⊞₂ (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [h_step_6228] at hΔ
    linarith [h_step_31801.1, h_step_47094.2, h_step_55576]
  have hr : dist ((J.Y U ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) (J.Y U ⊞₂ (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt aux_sym_4352)
  have h_step_24577 : dist ((ζ.Y X ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) ((J.Y U ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have h_step_21034 : dist (J.Y U ⊞₂ (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P)) (J.Y U ⊞₂ (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P)) ≤ δ := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have h_step_4165 : dist ((J.Y U ⊞₂ aux_sym_9505 W B') ⊞₂ aux_sym_9505 W P) ((ζ'.Y X' ⊞₂ aux_sym_9505 W B') ⊞₂ aux_sym_9505 W P) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have h_step_11195 : dist ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B') ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) ≤ δ := by
    rw [← aux_sym_5841, ← aux_sym_9904]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add, aux_sym_7494 (aux_sym_9505 W P) (aux_sym_9505 W B'), aux_sym_7494 (aux_sym_9505 W P) (aux_sym_9505 W B₁), dist_comm]
    exact hδ
  have h_step_25190 : dist ((ζ.Y X ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) ((J.Y U ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P)
      ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ aux_sym_9505 W B₁) ⊞₂ aux_sym_9505 W P) (J.Y U ⊞₂ (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P))
      ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁)
    have aux_sym_9222 := dist_triangle (J.Y U ⊞₂ (aux_sym_9505 W B₁ ⊞₂ aux_sym_9505 W P)) (J.Y U ⊞₂ (aux_sym_9505 W B' ⊞₂ aux_sym_9505 W P))
      ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁)
    have aux_sym_8421 := dist_triangle ((J.Y U ⊞₂ aux_sym_9505 W B') ⊞₂ aux_sym_9505 W P) ((ζ'.Y X' ⊞₂ aux_sym_9505 W B') ⊞₂ aux_sym_9505 W P)
      ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁)
    rw [aux_sym_5246.2.2] at aux_sym_9222 h_step_21034
    rw [aux_sym_7669] at aux_sym_8421 h_step_4165
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ aux_sym_9505 W P) (y := ζ'.Y X' ⊞₂ aux_sym_9505 W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) (y := (ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁)
  have hsq : dist (ζ.Y X ⊞₂ aux_sym_9505 W P) (ζ'.Y X' ⊞₂ aux_sym_9505 W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) ((ζ'.Y X' ⊞₂ aux_sym_9505 W P) ⊞₂ aux_sym_9505 W B₁) ^ 2 := by
    exact le_of_eq (by rw [aux_sym_10678.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans h_step_25190

end aux_sym_10207.aux_sym_7357.AuxNs4868
