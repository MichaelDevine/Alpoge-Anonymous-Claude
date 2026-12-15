import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs2634
variable {n : ℕ}

theorem polynomial_rings_eq_lem_2016 (A : E n →L[ℝ] E n) (g g' : CoreArithmeticNs1920 n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem artin_galois_eventually_lem_68 {Z : MatrixLinearNs2890 n} (g g' : Z.M → CoreArithmeticNs1920 n) (a : ℂ) (c : ComplexAnalyticNs64 n Z.M) (y : E n) :
    convexMeasureDef_610 (fun x => g x + a • g' x) c y = convexMeasureDef_610 g c y + a • convexMeasureDef_610 g' c y := polynomial_rings_eq_lem_2016 _ _ _ _

theorem artin_galois_eq_lem_56 (C : PolynomialRingsNs32) {Z : MatrixLinearNs2890 n} (g g' : Z.M → CoreArithmeticNs1920 n) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDiffMemPred c) {x : Z.M} (hx : x ∈ c.source) :
    (convexMeasureDef_610 g c (c x)).det.re / (convexMeasureDef_610 g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, core_arithmetic_le_lem_4034⟩ := (C.MatrixLinearNs1222 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [convexMeasureDef_610, convexMeasureDef_610, c.left_inv hx, (core_arithmetic_le_lem_4034 _).2.2.1, (core_arithmetic_le_lem_4034 _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end CoreArithmeticNs2634

theorem core_arithmetic_eq_lem_12204 : PolynomialRingsNs32 → IsContDetExistsPred2 := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.CoreArithmeticNs3954 n
  obtain ⟨p, s, -⟩ := (C.MatrixLinearNs238 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (convexMeasureDef_610 Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : CoreArithmeticNs1920 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => convexMeasureDef_610 Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := convexMeasureDef_610 Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => convexMeasureDef_610 γ c (c q.2)) q :=
    ContinuousAt.comp (g := convexMeasureDef_610 γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have core_arithmetic_eq_lem_23628 : ContinuousAt (fun q : ℝ × Z.M => (convexMeasureDef_610 γ c (c q.2) + (q.1 : ℂ) • convexMeasureDef_610 Z.g c (c q.2)).det.re /
      (convexMeasureDef_610 Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.MatrixLinearNs1222 n).2.1 _ p).1.ne'
  refine core_arithmetic_eq_lem_23628.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← CoreArithmeticNs2634.artin_galois_eventually_lem_68]
  exact CoreArithmeticNs2634.artin_galois_eq_lem_56 C _ _ hc hu

end ProjectiveVarieties.CoreArithmeticNs3214
