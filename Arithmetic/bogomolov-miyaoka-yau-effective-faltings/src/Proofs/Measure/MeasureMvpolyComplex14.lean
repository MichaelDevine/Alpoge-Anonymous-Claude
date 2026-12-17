import Proofs.Measure.MeasureMvpolyComplexNeZero5

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1760

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X (n + 1)} {a : AuxStruct22 (n + 1)}

theorem of_complex_lem_643 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.aux_sym_8435 f) :
    (U.slice a).aux_sym_8435 f := by
  refine ((sh n X _ (aux_lem_4543 sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (aux_iff_lem_1057 U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := dist_eq_lem_52 sh hU hxU
  refine ⟨_, _, aux_lem_14977 U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (complex_deriv_lem_17 a).differentiableOn fun _ hz => hz

theorem of_complex_lem_764 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.AuxNs3221 f) :
    (U.slice a).AuxNs3221 f := by
  obtain ⟨b, C, hC, h⟩ := (mvpoly_eventually_le_lem_2 hf).exists
  obtain ⟨K, hK, hle⟩ := aux_le_lem_9245 a
  refine of_mvpoly_norm_lem (of_complex_lem_643 sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (aux_iff_lem_1057 U a x).1 hx
  rw [eval_eq_lem_47, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (lt_of_complex_lem_25 _).le

theorem aux_lem_5486 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.AuxNs670 B) :
    (U.slice a).AuxNs670 B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => of_complex_lem_764 sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem aux_lem_10657 : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := aux_le_lem_9245 a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((aux_iff_lem_1057 U a x).1 hx).2] at this
  rw [aux_sym_2191.α, aux_sym_2191.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (lt_of_complex_lem_25 _).ne']
  exact Real.log_le_log (lt_of_complex_lem_25 _) this

omit [TopologicalSpace X] in
theorem aux_lem_15326 : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := aux_le_lem_6625 a ((U.slice a).p x)
  rw [((aux_iff_lem_1057 U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (lt_of_complex_lem_25 _) (by linarith)

end AuxNs1760

end aux_sym_5167.aux_sym_7962.AuxNs362
