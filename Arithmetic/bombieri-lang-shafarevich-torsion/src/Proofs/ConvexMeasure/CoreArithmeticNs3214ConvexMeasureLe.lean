import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart5
import Proofs.MatrixLinear.CoreArithmeticNs2394MatrixLinearEq

set_option autoImplicit false

open Filter Topology Complex MeasureTheory UniformSpace
open scoped ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem ConvexMeasureNs386.convex_measure_le_lem_2416 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : ConvexMeasureNs1070 n V)
    (core_arithmetic_eq_lem_23628 : IsConvexMeasureLePred144) {X : MatrixLinearNs2890 n} (x : X.M) (c : ℝ) (v : V) (l : List (X.M → E n →L[ℝ] E n))
    (h : ∀ ν ∈ l, ∀ w, convexMeasureDef_628 (X.g x) (norm_sum_le_lem (ν x) w) ≤ c ^ 2 * convexMeasureDef_628 (X.g x) w) :
    (G.q (G.convex_measure_le_lem_2416 l x v) (G.σ (X.g x) (G.convex_measure_le_lem_2416 l x v))).re ≤ ((n * c) ^ 2) ^ l.length * (G.q v (G.σ (X.g x) v)).re := by
  induction l with
  | nil =>
    have e : G.convex_measure_le_lem_2416 [] x v = v := rfl
    rw [e, List.length_nil, pow_zero, one_mul]
  | cons ν l ih =>
    have e : G.convex_measure_le_lem_2416 (ν :: l) x v = G.sumDef_80 (ν x) (G.convex_measure_le_lem_2416 l x v) := rfl
    rw [e, List.length_cons, pow_succ' (((n : ℝ) * c) ^ 2), mul_assoc (((n : ℝ) * c) ^ 2)]
    exact (core_arithmetic_eq_lem_23628 n V G _ _ c (X.pos x) (h ν (List.mem_cons.2 (Or.inl rfl))) _).trans
      (mul_le_mul_of_nonneg_left (ih fun ν' m => h ν' (List.mem_cons_of_mem _ m)) (sq_nonneg _))

theorem convex_measure_eq_lem_202 : CoreArithmeticNs2628 → IsDetDerivExistsPred → IsMatrixLinearEqPred1522 → IsDetExistsPred → IsMatrixLinearExistsPred72 := by
  intro H l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 n V _ _ _ G
  obtain ⟨C, hC⟩ := (l1 n V G).1
  refine ⟨max C 0, fun Z X K ψ F ho hle r b fr l c hl => ?_⟩
  obtain ⟨s, hs, -, matrix_linear_eq_lem_10524⟩ := core_arithmetic_le_lem_1308 n V G Z K X ψ F ho r b fr l fun q hq => (hl q hq).1
  obtain ⟨-, matrixLinearDef_1242, hcont, -⟩ := sqrtNormIntegralDef n V G Z X ψ F ho
  have core_arithmetic_ne_zero_lem_632 := ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1
  have h1 := ((H.MatrixLinearNs1214 K.S K.P core_arithmetic_ne_zero_lem_632 r b fr).2.2.2.2.2.2.2.1 (s : Completion K.S)).1
  rw [Completion.norm_coe, ((H.ConvexMeasureNs358 n V G Z K).1 s).2, matrix_linear_eq_lem_10524] at h1
  rw [← integral_const_mul]
  haveI := K.convex_measure_eq_lem_7024.1
  refine h1.trans (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) (.of_forall fun z => ?_))
  have hp := X.pos (ψ z)
  obtain ⟨d1, d2, -⟩ := (H.MatrixLinearNs1222 n).2.1 _ hp
  obtain ⟨u, hu⟩ : ∃ u, u = G.convex_measure_le_lem_2416 (l.map Prod.snd) (ψ z) (F z • G.top) := ⟨_, rfl⟩
  have e : K.ι s z = G.Γ (matrix_det_prod_eq_lem ψ z) u := by
    rw [hs, hu, map_smul, map_smul]
    rfl
  have t : (G.q (F z • G.top) (G.σ (X.g (ψ z)) (F z • G.top))).re = ‖F z‖ ^ 2 := by
    have core_arithmetic_eq_lem_856 : G.q G.top G.top = 1 := G.convex_measure_eq_lem_2000
    rw [map_smul (G.σ _), CoreArithmeticNs2394.matrix_linear_eq_lem_8486 G H.A1 H.ArtinGaloisNs678 hp, map_smul (G.q (F z • G.top)), map_smulₛₗ G.q,
      ContinuousLinearMap.smul_apply, core_arithmetic_eq_lem_856, smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re,
      Complex.normSq_eq_norm_sq]
  have k := ConvexMeasureNs386.convex_measure_le_lem_2416 G H.MatrixLinearNs628 (ψ z) c (F z • G.top) (l.map Prod.snd) fun ν m w => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    exact (hl q hq).2 _ w
  rw [← hu, t, List.length_map] at k
  have p : 0 ≤ (G.q u (G.σ (X.g (ψ z)) u)).re := by
    by_cases h0 : u = 0
    · simp [h0]
    · exact ((H.CoreArithmeticNs2394 n V G _ hp).2.2.1 u h0).le
  have a := hC _ _ _ u (Z.pos z) hp (matrixLinearDef_1242 z) (hle z)
  rw [d2, Complex.div_ofReal_re (G.q u _)] at a
  have m : C * ((G.q u (G.σ (X.g (ψ z)) u)).re / (X.g (ψ z)).det.re) ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [mul_assoc (max C 0), ← mul_div_assoc ((((n : ℝ) * c) ^ 2) ^ l.length)]
    exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right k d1.le) (div_nonneg p d1.le) (le_max_right _ _)
  have z0 : 0 ≤ max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg (sq_nonneg _) _)) (div_nonneg (sq_nonneg _) d1.le)
  have f : norm_integral_eq_of_measurable_lem G Z (K.ι s) z ^ 2 ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [norm_integral_eq_of_measurable_lem, e, Real.sq_sqrt']
    exact max_le (a.trans m) z0
  exact f

end ProjectiveVarieties.CoreArithmeticNs3214
