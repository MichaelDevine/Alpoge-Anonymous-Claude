import Proofs.Measure.MeasurableMeasureIntegral32
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs4502
variable {n : ℕ}

theorem aux_eq_lem_4721 (A : E n →L[ℝ] E n) (g g' : aux_sym_5046 n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem aux_lem_10383 {Z : AuxNs6851 n} (g g' : Z.M → aux_sym_5046 n) (a : ℂ) (c : AuxStruct121 n Z.M) (y : E n) :
    auxDef_9352 (fun x => g x + a • g' x) c y = auxDef_9352 g c y + a • auxDef_9352 g' c y := aux_eq_lem_4721 _ _ _ _

theorem aux_sym_177 (C : AuxStruct12) {Z : AuxNs6851 n} (g g' : Z.M → aux_sym_5046 n) {c : AuxStruct121 n Z.M} (hc : complexDerivDef_28 c) {x : Z.M} (hx : x ∈ c.source) :
    (auxDef_9352 g c (c x)).det.re / (auxDef_9352 g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, aux_sym_6523⟩ := (C.aux_sym_4746 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [auxDef_9352, auxDef_9352, c.left_inv hx, (aux_sym_6523 _).2.2.1, (aux_sym_6523 _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end AuxNs4502

theorem aux_lem_15823 : AuxStruct12 → detComplexContinuousDef_3 := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.aux_sym_10825 n
  obtain ⟨p, s, -⟩ := (C.aux_sym_753 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (auxDef_9352 Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : aux_sym_5046 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => auxDef_9352 Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := auxDef_9352 Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => auxDef_9352 γ c (c q.2)) q :=
    ContinuousAt.comp (g := auxDef_9352 γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have aux_sym_10106 : ContinuousAt (fun q : ℝ × Z.M => (auxDef_9352 γ c (c q.2) + (q.1 : ℂ) • auxDef_9352 Z.g c (c q.2)).det.re /
      (auxDef_9352 Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.aux_sym_4746 n).2.1 _ p).1.ne'
  refine aux_sym_10106.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← AuxNs4502.aux_lem_10383]
  exact AuxNs4502.aux_sym_177 C _ _ hc hu

end aux_sym_7646.aux_sym_8701
