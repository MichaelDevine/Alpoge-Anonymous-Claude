module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodLogEqZero
public import Proofs.Measure.MeasureFilterDistLe23

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ZmodLogNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {σ Pl h_step_43816 : Type}

theorem aux_injective_lem_149 (e : aux_sym_6449 Pl h_step_43816 σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.auxDef_439 B, e.aux_sym_1769 B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [aux_sym_6449.auxDef_439, aux_sym_6449.aux_sym_1769] at h1 h2
  by_cases hα : e.auxDef_6190 α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem aux_lem_9179 [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : aux_sym_1797 → Box q') (hX : AuxNs2909 X) :
    Indep (fun o => e.auxDef_439 (X o)) (fun o => e.aux_sym_1769 (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.auxDef_6190 α) (fun α => ZMod (q' α))
  have hU : AuxNs2909 fun o => f (X o) := aux_sym_1069.aux_lem_17925 hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (aux_sym_3104.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [aux_sym_6449.auxDef_439]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [aux_sym_6449.aux_sym_1769]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem sqrt_card_le_of_log_lem {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (aux_sym_2090 : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_step_6656 : 1 ≤ Hn) (aux_sym_5952 : 4 ≤ J) (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_step_47700 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : AuxStruct302 w (Box q)) (X : aux_sym_1797 → Box (e.aux_sym_4055 a q)) (hX : AuxNs2909 X) :
    aux_sym_2804 ((e.nnrealDef_8 hν wi t R ha y).Y X) ≤
      aux_sym_2804 ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.auxDef_15 (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := le_of_nnreal_lem_21 (w := w) 1 e.auxDef_439 e.aux_sym_1769 (aux_injective_lem_149 e)
    (nnreal_aux 1 (e.aux_sym_9978 a wi) (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi)
      (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.auxDef_15 (ν v) y))) X hX
    (aux_lem_9179 e X hX)
  have hF : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_9978 a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.aux_sym_9978 a wi (X o)) := hX.1.comp (e.aux_sym_9978 a wi)
    have hsq := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hL
    have hH := e.log_card_le_lem_40 ha aux_sym_2090 hw hwH h_step_6656 aux_sym_5952 X hX aux_sym_3898
    rw [← hϖ] at hH
    have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_9978 a wi (X o)) := aux_sym_6881 _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h_step_47700, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change aux_sym_2804 ((aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.auxDef_15 (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 fun o => e.aux_sym_9978 a wi (X o)) ≤ _
  refine (AuxNs4126.aux_le_lem_3726 _ _).trans ?_
  rw [aux_eq_lem_14871]
  simp only [NNReal.coe_one, one_mul]
  linarith

end aux_sym_10207.aux_sym_5838.ZmodLogNs
