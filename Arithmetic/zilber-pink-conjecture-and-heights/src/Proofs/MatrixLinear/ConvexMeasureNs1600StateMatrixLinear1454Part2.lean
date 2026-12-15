module
public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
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
    σ.d.convexMeasureDef_370 (x ⊞₂ n) = σ.d.convexMeasureDef_370 x ⊞₂ σ.d.convexMeasureDef_370 n ∧ σ.d.convexMeasureDef_370 (x ⊞₂ n') = σ.d.convexMeasureDef_370 x ⊞₂ σ.d.convexMeasureDef_370 n' := by
  have o : FilteredRingGrading.ConvexMeasureShiftNs (σ.d.convexMeasureDef_370 n) (σ.d.convexMeasureDef_370 n') := σ.matrix_linear_eq_lem_3368 (n, n') h
  have := ((convex_measure_eq_lem_2786 σ.d o).polynomial_rings_iff_lem_330 x).1 hx
  have := o.convex_measure_iff_lem_230 (σ.d.convexMeasureDef_370 x)
  constructor <;> apply σ.d.core_arithmetic_eq_lem_24402 <;> linarith [σ.d.convex_measure_iff_lem_230 x n, σ.d.convex_measure_iff_lem_230 x n']
theorem MatrixLinearStateNs.matrix_linear_le_lem_898 (σ : MatrixLinearStateNs 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, FilteredRingGrading.WittSubspacePointsNs4 g.1 g.2 V) :
    ∃ τ : MatrixLinearStateNs 𝒢, (∀ x y, tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 x) (σ.d.convexMeasureDef_370 y) ≤ tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 x) (τ.d.convexMeasureDef_370 y)) ∧
      (∀ z, tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 V) = tensorLiouvilleDef_126 (σ.d.convexMeasureDef_370 z) (σ.d.convexMeasureDef_370 V)) ∧
      ∀ z x, tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 x ⊞₂ τ.d.convexMeasureDef_370 V) =
        tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 x) + tensorLiouvilleDef_126 (τ.d.convexMeasureDef_370 z) (τ.d.convexMeasureDef_370 V) := by
  obtain ⟨N', d', V', -, hg, -, -, h_eq_hyp_3362, -⟩ :=
    ConvexMeasureNs826.tensor_liouville_exists_lem_10 σ.N (σ.d.convexMeasureDef_370 V) (ConvexMeasureNs826.ConvexMeasureNs1594.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', matrixLinearDef_90 σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [matrix_linear_eq_lem_13052]
  · have o := σ.matrix_linear_eq_lem_3368 g hg'
    refine h_eq_hyp_3362 _ _ o ((o.polynomial_rings_iff_lem_330 _).2 (le_antisymm (o.convex_measure_iff_lem_230 _) ?_))
    linarith [σ.d.convex_measure_iff_lem_230 V g.1, σ.d.convex_measure_iff_lem_230 V g.2, ((convex_measure_eq_lem_2786 σ.d o).polynomial_rings_iff_lem_330 V).1 (hV g hg')]
  exacts [d'.convex_measure_iff_lem_230 _ _, hg.integral_eq_lem_164 _, hg.matrix_linear_eq_lem_3368.convex_measure_le_lem_3684 (hg.polynomial_rings_prop_lem_2038 _) (hg.polynomial_rings_prop_lem_2038 _)]
theorem convex_measure_eq_lem_6714 {L : Type*} [CoreArithmeticExtendNs4 L] {n n' x y : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) (hy : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : FilteredRingGrading.WittSubspacePointsNs4 n n' (x ⊞₂ y) := h.convex_measure_eq_lem_6714 hx hy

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
  simp [zmod_ne_zero_lem_110]
theorem zmod_ne_zero_lem_74 (s : OnePoint (ZMod p)) : coreArithmeticDef_1870 s ≠ 0 := fun h =>
  zmod_ne_zero_lem_16 s (by rw [h, map_zero])
theorem zmod_eq_zero_lem_24 (s : OnePoint (ZMod p)) : absZmodDef_42 s (absZmodDef_34 s) = 0 := matrix_linear_iff_of_zmod_lem_2.2 rfl
theorem zmod_eq_lem_100 : absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absZmodDef_34]
theorem matrix_linear_eq_of_zmod_lem_38 (s : OnePoint (ZMod p)) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s ∧ g.1 (e p 1) = coreArithmeticDef_1870 s ∧
      IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = absZmodDef_42 s := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![absZmodDef_34 s, coreArithmeticDef_1870 s] ![absZmodDef_6 s, absZmodDef_42 s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, absZmodDef_6, convex_measure_eq_lem_5268, matrix_linear_eq_of_zmod_lem_28])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, absZmodDef_6, absZmodDef_34, coreArithmeticDef_1870, absZmodDef_42])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def zmodZmodDef_80 (s : OnePoint (ZMod p)) : MatrixLinearNs2728 p := (matrix_linear_eq_of_zmod_lem_38 s).choose
theorem zmod_eq_lem_1164 (s : OnePoint (ZMod p)) : (zmodZmodDef_80 s).1 (e p 0) = absZmodDef_34 s :=
  (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.1
theorem zmod_eq_lem_48 (s : OnePoint (ZMod p)) : (zmodZmodDef_80 s).1 (e p 1) = coreArithmeticDef_1870 s :=
  (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.2.1
theorem submodule_zmod_eq_lem_6 (s : OnePoint (ZMod p)) : IsAbsZmodEqPred2 (zmodZmodDef_80 s) (IsZmodEventuallyPred p 1) = absZmodDef_42 s :=
  (matrix_linear_eq_of_zmod_lem_38 s).choose_spec.2.2
theorem submodule_zmod_eq_lem_28 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {absZmodDef_34 s, coreArithmeticDef_1870 s} := by
  induction s using OnePoint.rec with
  | infty => simp only [absZmodDef_34, coreArithmeticDef_1870]; rw [Set.pair_comm]
  | coe s =>
    simp only [absZmodDef_34, coreArithmeticDef_1870]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem lin_indep_zmod_eq_lem_6 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (IsZmodEventuallyPred p 0) h, by simpa using congrArg (IsZmodEventuallyPred p 1) h⟩

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
theorem matrix_linear_eq_of_zmod_lem_94 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) : X.V = X.F (absZmodDef_34 s) ⊞₂ X.F (coreArithmeticDef_1870 s) :=
  X.matrix_linear_eq_of_lin_indep_submodule_lem_18 lin_indep_zmod_eq_lem_6 (submodule_zmod_eq_lem_28 s)
theorem matrix_linear_eq_lem_10562 {X Y : ConvexMeasureNs34 a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (matrix_linear_ne_zero_lem 1))
theorem convex_measure_ne_lem_114 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).V = t • X.V := (convex_measure_eq_lem_5054 t _ _).symm
theorem matrix_linear_eq_lem_9052 {X Y Z : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : ConvexMeasureNs34 a) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (U.f i) (U.h i) := U.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)
  have k {U W : ConvexMeasureNs34 a} (hc : ConvexMeasureNs92 U W) (i j : ℕ) : W.IsMatrixLinearEqPred1266 j (U.f i) :=
    hc.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 j) (by simp) (matrix_linear_ne_zero_lem i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (matrix_linear_ne_zero_lem 0), h.F (matrix_linear_ne_zero_lem 1),
    ← (o Y 1).convex_measure_eq_lem_1594 ((o Y 1).convex_measure_eq_lem_6714 (k h.1 0 1) (k Y.matrix_linear_eq_lem_12230 0 1)) (k h.1 1 1),
    (o X 1).convex_measure_eq_lem_1594 (k X.matrix_linear_eq_lem_12230 0 1) (k h.1.symm 0 1), convex_measure_eq_lem_5090 (Y.f 0) (X.f 1),
    ← (o Y 0).convex_measure_eq_lem_1594 (k h.1 0 0) (k h.1 1 0),
    (o Y 1).convex_measure_eq_lem_1594 ((o Y 1).convex_measure_eq_lem_6714 (k h.1 0 1) (k h.1 1 1)) (k Y.matrix_linear_eq_lem_12230 0 1)]
theorem convex_measure_le_of_abs_lem_6 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [abs_le_lem_16, abs_le_lem_16, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1), Y.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1), h.lin_indep_integral_zmod_eq_zero_lem_2 (matrix_linear_ne_zero_lem 1)]
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem convex_measure_eq_lem_1862 (X : ConvexMeasureNs34 a) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 / 2 := by
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, X.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708 s s]; simp [convex_measure_eq_lem_828]

end Frames

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
