module

public import Proofs.ConvexMeasure.MatrixLinearNs370Approx

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176

section State
variable {K : Type} [Field K] {M N P : ConvexMeasureNs826.{0} K}
def matrixLinearDef_1454 (M : ConvexMeasureNs826.{0} K) : ConvexMeasureNs826.ConvexMeasureNs2184 M M where
  matrixLinearDef_1292 _ _ := OrderHom.id
  matrix_linear_eq_lem_8036 _ _ _ := rfl
  convex_measure_eq_lem_4392 _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  matrix_linear_eq_lem_10316 _ _ := rfl
def matrixLinearDef_90 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (d' : ConvexMeasureNs826.ConvexMeasureNs2184 N P) : ConvexMeasureNs826.ConvexMeasureNs2184 M P where
  matrixLinearDef_1292 ι _ := (d'.matrixLinearDef_1292 ι).comp (d.matrixLinearDef_1292 ι)
  matrix_linear_eq_lem_8036 ι _ A := (d'.matrix_linear_eq_lem_8036 ι _).trans (d.matrix_linear_eq_lem_8036 ι A)
  convex_measure_eq_lem_4392 ι _ := by simp [d.convex_measure_eq_lem_4392, d'.convex_measure_eq_lem_4392]
  map_le t A := (d'.map_le t _).trans ((d'.matrixLinearDef_1292 _).mono (d.map_le t A))
  le_comap t B := ((d'.matrixLinearDef_1292 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  matrix_linear_eq_lem_10316 A B := by simp [d.matrix_linear_eq_lem_10316, d'.matrix_linear_eq_lem_10316]
theorem matrix_linear_eq_lem_13052 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (d' : ConvexMeasureNs826.ConvexMeasureNs2184 N P) (x) :
    (matrixLinearDef_90 d d').convexMeasureDef_370 x = d'.convexMeasureDef_370 (d.convexMeasureDef_370 x) := rfl

structure MatrixLinearStateNs (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : ConvexMeasureNs826.{0} K
  d : ConvexMeasureNs826.ConvexMeasureNs2184 M N
  matrix_linear_eq_lem_3368 : ∀ g ∈ 𝒢, FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 g.1) (d.convexMeasureDef_370 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def MatrixLinearStateNs.init (h : ∀ g ∈ 𝒢, FilteredRingGrading.ConvexMeasureShiftNs g.1 g.2) : MatrixLinearStateNs 𝒢 := ⟨M, matrixLinearDef_1454 M, h⟩
theorem MatrixLinearStateNs.matrix_linear_mem_lem_844 (h : ∀ g ∈ 𝒢, FilteredRingGrading.ConvexMeasureShiftNs g.1 g.2) (x) : (MatrixLinearStateNs.init h).d.convexMeasureDef_370 x = x := rfl

theorem MatrixLinearStateNs.core_arithmetic_eq_lem_24402 (σ : MatrixLinearStateNs 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    σ.d.convexMeasureDef_370 (x ⊞₂ n) = σ.d.convexMeasureDef_370 x ⊞₂ σ.d.convexMeasureDef_370 n ∧ σ.d.convexMeasureDef_370 (x ⊞₂ n') = σ.d.convexMeasureDef_370 x ⊞₂ σ.d.convexMeasureDef_370 n' :=
  have h₁ := convex_measure_eq_lem_402 σ.d (σ.matrix_linear_eq_lem_3368 _ h) hx
  ⟨convex_measure_eq_lem_5672 σ.d h₁.2.1.le, convex_measure_eq_lem_5672 σ.d h₁.2.2.le⟩

theorem MatrixLinearStateNs.matrix_linear_le_lem_898 (σ : MatrixLinearStateNs 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, FilteredRingGrading.WittSubspacePointsNs4 g.1 g.2 V) :
    ∃ τ : MatrixLinearStateNs 𝒢, (∀ x y, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 x) (σ.d.convexMeasureDef_370 y) ≤ tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 x) (τ.d.convexMeasureDef_370 y)) ∧
      (∀ z, tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 V) = tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 z) (σ.d.convexMeasureDef_370 V)) ∧
      ∀ z x, tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 x ⊞₂ τ.d.convexMeasureDef_370 V) =
        tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 x) + tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 V) := by
  obtain ⟨N, c, V', hc⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 σ.N (σ.d.convexMeasureDef_370 V)
  have matrix_linear_eq_lem_3368 : ∀ g ∈ 𝒢, FilteredRingGrading.ConvexMeasureShiftNs ((matrixLinearDef_90 σ.d c).convexMeasureDef_370 g.1) ((matrixLinearDef_90 σ.d c).convexMeasureDef_370 g.2) := fun g hg => by
    rw [matrix_linear_eq_lem_13052, matrix_linear_eq_lem_13052]
    exact (convex_measure_prop_lem_1612 hc (σ.matrix_linear_eq_lem_3368 g hg) (convex_measure_eq_lem_402 σ.d (σ.matrix_linear_eq_lem_3368 g hg) (hV g hg)).1).1
  refine ⟨⟨N, matrixLinearDef_90 σ.d c, matrix_linear_eq_lem_3368⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [matrix_linear_eq_lem_13052]
  · exact convex_measure_le_lem_2206 c _ _
  · exact hc.integral_eq_lem_164 _
  · exact ConvexMeasureNs1122.convex_measure_le_lem_3684 hc.matrix_linear_eq_lem_3368 ((hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 (σ.d.convexMeasureDef_370 x)))
      ((hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 (σ.d.convexMeasureDef_370 z)))

theorem convex_measure_eq_lem_6714 {L : Type*} [CoreArithmeticExtendNs4 L] {n n' x y : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x)
    (hy : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : FilteredRingGrading.WittSubspacePointsNs4 n n' (x ⊞₂ y) :=
  (h.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box h ((h.polynomial_rings_iff_lem_330 _).1 hx) ((h.polynomial_rings_iff_lem_330 _).1 hy))
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def coreArithmeticDef_1870 : OnePoint (ZMod p) → ArtinGaloisStruct14 p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def absZmodDef_6 : OnePoint (ZMod p) → PolynomialRingsNs232 p
  | OnePoint.infty => IsZmodEventuallyPred p 1
  | (_ : ZMod p) => IsZmodEventuallyPred p 0
theorem zmod_ne_zero_lem_110 (s : OnePoint (ZMod p)) : absZmodDef_42 s (coreArithmeticDef_1870 s) = 1 := by
  induction s using OnePoint.rec <;> simp [absZmodDef_42, coreArithmeticDef_1870]
theorem zmod_ne_zero_lem_16 (s : OnePoint (ZMod p)) : absZmodDef_42 s (coreArithmeticDef_1870 s) ≠ 0 := by
  rw [zmod_ne_zero_lem_110]; exact one_ne_zero
theorem zmod_ne_zero_lem_74 (s : OnePoint (ZMod p)) : coreArithmeticDef_1870 s ≠ 0 := fun h => zmod_ne_zero_lem_16 s (by rw [h, map_zero])
theorem zmod_eq_zero_lem_24 (s : OnePoint (ZMod p)) : absZmodDef_42 s (absZmodDef_34 s) = 0 := matrix_linear_iff_of_zmod_lem_2.2 rfl
theorem zmod_eq_lem_100 : absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absZmodDef_34]

theorem matrix_linear_eq_of_zmod_lem_38 (s : OnePoint (ZMod p)) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s ∧ g.1 (e p 1) = coreArithmeticDef_1870 s ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = absZmodDef_42 s := by
  have hf : MatrixLinearNs2146 p (absZmodDef_6 s) := by induction s using OnePoint.rec <;> exact convex_measure_eq_lem_5268 _
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![absZmodDef_34 s, coreArithmeticDef_1870 s] ![absZmodDef_6 s, absZmodDef_42 s]
    (fun i => by fin_cases i; exacts [hf, matrix_linear_eq_of_zmod_lem_28 s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [absZmodDef_6, absZmodDef_42, absZmodDef_34, coreArithmeticDef_1870])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def zmodZmodDef_80 (s : OnePoint (ZMod p)) : MatrixLinearNs2728 p := (matrix_linear_eq_of_zmod_lem_38 s).choose
theorem zmod_eq_lem_1164 (s : OnePoint (ZMod p)) : (zmodZmodDef_80 s).1 (e p 0) = absZmodDef_34 s := (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.1
theorem zmod_eq_lem_48 (s : OnePoint (ZMod p)) : (zmodZmodDef_80 s).1 (e p 1) = coreArithmeticDef_1870 s := (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.2.1
theorem submodule_zmod_eq_lem_6 (s : OnePoint (ZMod p)) : IsAbsZmodEqPred2 (zmodZmodDef_80 s) (IsZmodEventuallyPred p 1) = absZmodDef_42 s :=
  (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.2.2

theorem submodule_zmod_eq_lem_28 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {absZmodDef_34 s, coreArithmeticDef_1870 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem lin_indep_zmod_eq_lem_6 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (IsZmodEventuallyPred p 0) h, by simpa using congrArg (IsZmodEventuallyPred p 1) h⟩

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
theorem matrix_linear_eq_of_zmod_lem_94 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) : X.V = X.F (absZmodDef_34 s) ⊞₂ X.F (coreArithmeticDef_1870 s) :=
  X.matrix_linear_eq_of_lin_indep_submodule_lem_18 lin_indep_zmod_eq_lem_6 (submodule_zmod_eq_lem_28 s)
theorem matrix_linear_eq_lem_10562 {X Y : ConvexMeasureNs34 a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (matrix_linear_ne_zero_lem 0), h.F (matrix_linear_ne_zero_lem 1)]
theorem convex_measure_ne_lem_114 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).V = t • X.V := (convex_measure_eq_lem_5054 t _ _).symm
theorem matrix_linear_eq_lem_9052 {X Y Z : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have matrix_linear_eq_lem_3368 : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (Y.f i) (Y.h i) := fun i => Y.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)
  have par : ∀ {W : ConvexMeasureNs34 a}, ConvexMeasureNs92 W Y → ∀ i j, ConvexMeasureNs1122 (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((matrix_linear_eq_lem_3368 i).polynomial_rings_iff_lem_330 _).1 (hW.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have h_step_hyp_5732 : ∀ i, ConvexMeasureNs1122 (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (matrix_linear_ne_zero_lem 0), h.F (matrix_linear_ne_zero_lem 1),
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_lem_3368 1) (ConvexMeasureNs1122.box (matrix_linear_eq_lem_3368 1) (par h.1 1 0) (par Y.matrix_linear_eq_lem_12230 1 0)) (par h.1 1 1),
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_lem_3368 1) (h_step_hyp_5732 1) (par Y.matrix_linear_eq_lem_12230 1 0), convex_measure_eq_lem_5090 (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_lem_3368 0) (par h.1 0 1) (par h.1 0 0), convex_measure_eq_lem_5090 (X.f 1)]
theorem convex_measure_le_of_abs_lem_6 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1), Y.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1),
      h.lin_indep_integral_zmod_eq_zero_lem_2 (matrix_linear_ne_zero_lem 1)]
  rw [V, V]
  linarith [convex_measure_eq_lem_7224 (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem convex_measure_eq_lem_1862 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 := by
  rw [← convex_measure_eq_zero_lem_266, X.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708, ite_eq_left rfl, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266]
end Frames

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
