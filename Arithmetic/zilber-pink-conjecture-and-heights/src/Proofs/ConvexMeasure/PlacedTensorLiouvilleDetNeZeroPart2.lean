module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs948
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem det_ne_zero_of_fin_place_matrix_lem (v : OnePoint K) : (matrixDef_26 v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [matrixDef_26, Matrix.det_fin_two]

theorem artin_galois_ne_lem_60 {v w : OnePoint K} (h : v ≠ w) :
    matrixDef_26 v 0 0 * matrixDef_26 w 0 1 ≠ matrixDef_26 v 0 1 * matrixDef_26 w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [matrixDef_26, eq_comm]

structure ConvexMeasureNs44 (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem card_eq_lem_442 (N : Finset (OnePoint K)) : ConvexMeasureNs44 N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun core_arithmetic_eq_lem_15176 => ⟨N.equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem ConvexMeasureNs44.sum_mem_lem_2 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : ConvexMeasureNs44 N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

def injDef_72 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, ConvexMeasureNs836 (z v) (R v)) : Data2 M k where
  g v := matrixDef_26 (nd v)
  det _ := det_ne_zero_of_fin_place_matrix_lem _
  IsMatrixLePred24 _ _ h := artin_galois_ne_lem_60 (inj.ne h)
  z := z
  R := R
  int := int

def IsInjSumEqPred2 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : MatrixLinearNs1896 M) : ℝ :=
  ∑ v, 𝔟.convex_measure_le_lem_46 (matrixDef_26 (nd v)) (z v) - 𝔟.matrix_linear_le_lem_12

theorem convex_measure_eq_of_inj_lem_18 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, ConvexMeasureNs836 (z v) (R v)) (𝔟 : MatrixLinearNs1896 M) : (injDef_72 inj z R int).IsInjSumEqPred2 𝔟 = IsInjSumEqPred2 nd z 𝔟 :=
  congrArg (· - 𝔟.matrix_linear_le_lem_12) <| Finset.sum_congr rfl fun v _ =>
    (MatrixLinearNs1896.matrix_linear_eq_lem_8522 (det_ne_zero_of_fin_place_matrix_lem (nd v)) 𝔟 (int v)).symm

def convexMeasureDef_366 (θ : ℝ) (z : M.F) : M.F := (z.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos

theorem convex_measure_eq_lem_932 (θ : ℝ) (z : M.F) (a : ℝ) : (convexMeasureDef_366 θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [convexMeasureDef_366]

theorem convex_measure_prop_lem_862 {z : M.F} {R : ℝ} (h : z.ConvexMeasureNs78 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs836 (convexMeasureDef_366 θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [convex_measure_eq_lem_932, convex_measure_eq_lem_932, Int.ceil_intCast], ?_, ?_⟩ <;> rw [convex_measure_eq_lem_932]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem mono_eq_lem_58 (𝔟 : MatrixLinearNs1896 M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.convex_measure_le_lem_46 (matrixDef_26 v) (convexMeasureDef_366 θ z) := fun θ θ' hθ =>
  MatrixLinearNs1896.matrix_linear_le_lem_8 (det_ne_zero_of_fin_place_matrix_lem v) 𝔟 fun a => by
    simpa only [convex_measure_eq_lem_932] using z.anti (by linarith)

private theorem mono_sum_eq_lem (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : MatrixLinearNs1896 M) :
    Monotone fun θ => ∑ v, 𝔟.convex_measure_le_lem_46 (matrixDef_26 (nd v)) (convexMeasureDef_366 θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => mono_eq_lem_58 𝔟 (nd v) (z v) hθ

theorem integrable_eq_lem_234 (𝔟 : MatrixLinearNs1896 M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.convex_measure_le_lem_46 (matrixDef_26 v) (convexMeasureDef_366 θ z)) volume 0 1 :=
  (mono_eq_lem_58 𝔟 v z).intervalIntegrable

theorem integrable_sum_eq_lem_2 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : MatrixLinearNs1896 M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.convex_measure_le_lem_46 (matrixDef_26 (nd v)) (convexMeasureDef_366 θ (z v))) volume 0 1 :=
  (mono_sum_eq_lem nd z 𝔟).intervalIntegrable

theorem integrable_eq_lem_120 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : MatrixLinearNs1896 M) :
    IntervalIntegrable (fun θ => IsInjSumEqPred2 nd (fun v => convexMeasureDef_366 θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (mono_sum_eq_lem nd z 𝔟 hθ) _

theorem integral_eq_lem_354 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : MatrixLinearNs1896 M) :
    IsInjSumEqPred2 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, IsInjSumEqPred2 nd (fun v => convexMeasureDef_366 θ (z v)) 𝔟 := by
  simp [IsInjSumEqPred2, intervalIntegral.integral_sub (integrable_sum_eq_lem_2 nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => integrable_eq_lem_234 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => MatrixLinearNs1896.integral_eq_lem_246 (det_ne_zero_of_fin_place_matrix_lem _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M}

theorem convex_measure_le_lem_3296 (inj : Function.Injective nd) (hz : ∀ v, (z v).ConvexMeasureNs78 R) (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    IsInjSumEqPred2 nd z 𝔟 + IsInjSumEqPred2 nd z h_step_hyp_22880 ≤ IsInjSumEqPred2 nd z (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880) + IsInjSumEqPred2 nd z (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) := by
  have I := integrable_eq_lem_120 nd z
  simp only [integral_eq_lem_354 nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [convex_measure_eq_of_inj_lem_18] using (injDef_72 inj _ _ fun v => convex_measure_prop_lem_862 (hz v) hθ).convex_measure_le_lem_3296 h h'

theorem convex_measure_le_lem_1046 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).ConvexMeasureNs78 R)
    (hz' : ∀ v, (d.convexMeasureDef_370 (z v)).ConvexMeasureNs78 R) (h : 𝔟.ConvexMeasureNs128) :
    IsInjSumEqPred2 nd z 𝔟 ≤ IsInjSumEqPred2 nd (fun v => d.convexMeasureDef_370 (z v)) (𝔟.core_arithmetic_le_of_poly_lem_2 d) := by
  rw [integral_eq_lem_354, integral_eq_lem_354]
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_eq_lem_120 _ _ _)
    (integrable_eq_lem_120 _ _ _) fun θ hθ => ?_
  simpa only [convex_measure_eq_of_inj_lem_18] using (injDef_72 inj _ _ fun v => convex_measure_prop_lem_862 (hz v) hθ).convex_measure_le_lem_1046 d
    (injDef_72 inj _ _ fun v => convex_measure_prop_lem_862 (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : ConvexMeasureNs412 K)

omit [Infinite K] in
theorem convex_measure_eq_lem_4910 : Λ.Q 0 = 1 := by simp [ConvexMeasureNs412.Q]
omit [Infinite K] in
theorem inj_eq_lem_522 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [ConvexMeasureNs412.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem inj_eq_lem_326 (f : ℕ) : Function.Injective (Λ.matrix_linear_exists_of_poly_lem f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def sumDef_304 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) : ℝ :=
  ∑ v ∈ N, 𝔟.convexMeasureDef_384 Λ f v (z v) - 𝔟.matrix_linear_le_lem_12 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem ConvexMeasureNs44.convex_measure_eq_lem_4222 (hN : ConvexMeasureNs44 N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) :
    sumDef_304 Λ N z f 𝔟 = IsInjSumEqPred2 (Λ.matrix_linear_exists_of_poly_lem f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [sumDef_304, IsInjSumEqPred2, MatrixLinearNs1896.convexMeasureDef_384, sub_div, Finset.sum_div, hN.sum_mem_lem_2]
  rfl

theorem convex_measure_le_lem_242 (hz : ∀ v, (z v).ConvexMeasureNs78 R) (f : ℕ) (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    sumDef_304 Λ N z f 𝔟 + sumDef_304 Λ N z f h_step_hyp_22880 ≤ sumDef_304 Λ N z f (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880) + sumDef_304 Λ N z f (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) := by
  have hE := card_eq_lem_442 N
  simp only [hE.convex_measure_eq_lem_4222 Λ z f, ← add_div]
  gcongr ?_ / _
  exact convex_measure_le_lem_3296 ((inj_eq_lem_326 Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem convex_measure_prop_lem_1500 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') {y : M.F} (h : y.ConvexMeasureNs78 R) : (d.convexMeasureDef_370 y).ConvexMeasureNs78 R :=
  ⟨fun a ha => (congrArg (d.matrixLinearDef_1292 Unit) (h.low a ha)).trans (d.convex_measure_eq_lem_4392 Unit),
    fun a ha => (congrArg (d.matrixLinearDef_1292 Unit) (h.high a ha)).trans d.matrix_eq_lem_420⟩

theorem convex_measure_le_lem_3456 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (hz : ∀ v, (z v).ConvexMeasureNs78 R) (f : ℕ) (h : 𝔟.ConvexMeasureNs128) :
    sumDef_304 Λ N z f 𝔟 ≤ sumDef_304 Λ N (fun v => d.convexMeasureDef_370 (z v)) f (𝔟.core_arithmetic_le_of_poly_lem_2 d) := by
  have hE := card_eq_lem_442 N
  rw [hE.convex_measure_eq_lem_4222 Λ z f, hE.convex_measure_eq_lem_4222 Λ _ f]
  gcongr
  simpa only [ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476] using convex_measure_le_lem_1046 d ((inj_eq_lem_326 Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => convex_measure_prop_lem_1500 d ((hz _).smul (Λ.Q f))) h

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
