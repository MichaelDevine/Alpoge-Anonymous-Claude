module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K]
structure ConvexMeasureNs1594 (G : Type) [Group G] (M : ConvexMeasureNs826.{0} K) extends CoreArithmeticNs170.ConvexMeasureNs1594 G M.toCoreArithmeticNs170 where
  matrixLinearDef_900 : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S
variable {G G' : Type} [Group G] [Group G'] {M N P : ConvexMeasureNs826.{0} K}
def ConvexMeasureNs1594.convexMeasureDef_370 (a : ConvexMeasureNs1594 G M) (g : G) (x : M.F) : M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (a.hom g) (a.matrixLinearDef_900 g Unit) x
def ConvexMeasureNs1594.comp (a : ConvexMeasureNs1594 G M) (ρ : G' →* G) : ConvexMeasureNs1594 G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  matrixLinearDef_900 g := a.matrixLinearDef_900 (ρ g)
@[simp] theorem ConvexMeasureNs1594.convex_measure_eq_lem_7254 (a : ConvexMeasureNs1594 G M) (ρ : G' →* G) (g x) : (a.comp ρ).convexMeasureDef_370 g x = a.convexMeasureDef_370 (ρ g) x := rfl

structure ConvexMeasureNs552 (a : ConvexMeasureNs1594 G M) (b : ConvexMeasureNs1594 G N) extends ConvexMeasureNs826.ConvexMeasureNs2184 M N where
  zmod_eq_lem_226 : ∀ g ι [Fintype ι] (S : M.Sub ι), matrixLinearDef_1292 ι ((a.hom g).app ι S) = (b.hom g).app ι (matrixLinearDef_1292 ι S)
structure ConvexMeasureNs142 (a : ConvexMeasureNs1594 G M) (b : ConvexMeasureNs1594 G N) where
  hom : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170
  matrixLinearDef_900 : ∀ ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (hom.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S
  zmod_eq_lem_226 : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : ConvexMeasureNs1594 G M} {b : ConvexMeasureNs1594 G N} {c : ConvexMeasureNs1594 G P}
def ConvexMeasureNs552.convexMeasureDef_370 (d : ConvexMeasureNs552 a b) (x : M.F) : N.F := d.toConvexMeasureNs2184.convexMeasureDef_370 x
def ConvexMeasureNs142.convexMeasureDef_370 (i : ConvexMeasureNs142 a b) (x : M.F) : N.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 i.hom (i.matrixLinearDef_900 Unit) x
theorem convex_measure_eq_lem_636 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.convex_measure_eq_lem_4092 B) = (φ.app ι A).convex_measure_eq_lem_4092 (φ.app κ B) := φ.matrix_linear_eq_lem_1308 A B
def ConvexMeasureNs142.core_arithmetic_le_of_poly_lem_2 (i : ConvexMeasureNs142 a b) : ConvexMeasureNs552 a b where
  matrixLinearDef_1292 ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  matrix_linear_eq_lem_8036 := i.matrixLinearDef_900
  convex_measure_eq_lem_4392 ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.core_arithmetic_eq_lem_4674 t A).ge
  le_comap t B := (i.hom.matrix_fld_26 t B).le
  matrix_linear_eq_lem_10316 A B := convex_measure_eq_lem_636 i.hom A B
  zmod_eq_lem_226 := i.zmod_eq_lem_226
@[simp] theorem ConvexMeasureNs142.tensor_liouville_eq_lem_750 (i : ConvexMeasureNs142 a b) (x) : i.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x = i.convexMeasureDef_370 x := rfl
def ConvexMeasureNs552.trans (d : ConvexMeasureNs552 a b) (d' : ConvexMeasureNs552 b c) : ConvexMeasureNs552 a c where
  matrixLinearDef_1292 ι _ := (d'.matrixLinearDef_1292 ι).comp (d.matrixLinearDef_1292 ι)
  matrix_linear_eq_lem_8036 ι _ A := (d'.matrix_linear_eq_lem_8036 ι _).trans (d.matrix_linear_eq_lem_8036 ι A)
  convex_measure_eq_lem_4392 ι _ := by simp [d.convex_measure_eq_lem_4392, d'.convex_measure_eq_lem_4392]
  map_le t A := (d'.map_le t _).trans ((d'.matrixLinearDef_1292 _).mono (d.map_le t A))
  le_comap t B := ((d'.matrixLinearDef_1292 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  matrix_linear_eq_lem_10316 A B := by simp [d.matrix_linear_eq_lem_10316, d'.matrix_linear_eq_lem_10316]
  zmod_eq_lem_226 g ι _ S := by simp [d.zmod_eq_lem_226, d'.zmod_eq_lem_226]
@[simp] theorem ConvexMeasureNs552.convex_measure_eq_lem_5526 (d : ConvexMeasureNs552 a b) (d' : ConvexMeasureNs552 b c) (x) :
    (d.trans d').convexMeasureDef_370 x = d'.convexMeasureDef_370 (d.convexMeasureDef_370 x) := rfl
def ConvexMeasureNs142.trans (i : ConvexMeasureNs142 a b) (i' : ConvexMeasureNs142 b c) : ConvexMeasureNs142 a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           core_arithmetic_eq_lem_4674 t A := by simp [i.hom.core_arithmetic_eq_lem_4674, i'.hom.core_arithmetic_eq_lem_4674]
           matrix_fld_26 t A := by simp [i.hom.matrix_fld_26, i'.hom.matrix_fld_26] }
  matrixLinearDef_900 ι _ S := (i'.matrixLinearDef_900 ι _).trans (i.matrixLinearDef_900 ι S)
  zmod_eq_lem_226 g ι _ S := by simp [i.zmod_eq_lem_226, i'.zmod_eq_lem_226]
@[simp] theorem ConvexMeasureNs142.convex_measure_eq_lem_5526 (i : ConvexMeasureNs142 a b) (i' : ConvexMeasureNs142 b c) (x) : (i.trans i').convexMeasureDef_370 x = i'.convexMeasureDef_370 (i.convexMeasureDef_370 x) := rfl
def ConvexMeasureNs142.core_arithmetic_eq_lem_114 (a : ConvexMeasureNs1594 G M) : ConvexMeasureNs142 a a where
  hom := { app ι _ := BoundedLatticeHom.id _, core_arithmetic_eq_lem_4674 _ _ := rfl, matrix_fld_26 _ _ := rfl }
  matrixLinearDef_900 _ _ _ := rfl
  zmod_eq_lem_226 _ _ _ _ := rfl
@[simp] theorem ConvexMeasureNs142.convex_measure_eq_lem_4480 (x) : (ConvexMeasureNs142.core_arithmetic_eq_lem_114 a).convexMeasureDef_370 x = x := rfl
def ConvexMeasureNs552.tensor_liouville_le_lem_2 (d : ConvexMeasureNs552 a b) (ρ : G' →* G) : ConvexMeasureNs552 (a.comp ρ) (b.comp ρ) :=
  { d.toConvexMeasureNs2184 with zmod_eq_lem_226 := fun g => d.zmod_eq_lem_226 (ρ g) }
def ConvexMeasureNs142.tensor_liouville_le_lem_2 (i : ConvexMeasureNs142 a b) (ρ : G' →* G) : ConvexMeasureNs142 (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, matrixLinearDef_900 := i.matrixLinearDef_900, zmod_eq_lem_226 := fun g => i.zmod_eq_lem_226 (ρ g) }
@[simp] theorem ConvexMeasureNs552.convex_measure_eq_lem_948 (d : ConvexMeasureNs552 a b) (ρ : G' →* G) (x) : (d.tensor_liouville_le_lem_2 ρ).convexMeasureDef_370 x = d.convexMeasureDef_370 x := rfl
@[simp] theorem ConvexMeasureNs142.convex_measure_eq_lem_948 (i : ConvexMeasureNs142 a b) (ρ : G' →* G) (x) : (i.tensor_liouville_le_lem_2 ρ).convexMeasureDef_370 x = i.convexMeasureDef_370 x := rfl

theorem ConvexMeasureNs1594.convex_measure_eq_lem_2502 (x : M.F) : a.convexMeasureDef_370 1 x = x := FilteredRingGrading.ext (funext fun _ => a.one Unit _)
theorem ConvexMeasureNs1594.convex_measure_eq_lem_3448 (g h) (x : M.F) : a.convexMeasureDef_370 (g * h) x = a.convexMeasureDef_370 g (a.convexMeasureDef_370 h x) :=
  FilteredRingGrading.ext (funext fun _ => a.mul g h Unit _)
theorem ConvexMeasureNs552.convex_measure_eq_lem_6662 (d : ConvexMeasureNs552 a b) (g x) : d.convexMeasureDef_370 (a.convexMeasureDef_370 g x) = b.convexMeasureDef_370 g (d.convexMeasureDef_370 x) :=
  FilteredRingGrading.ext (funext fun _ => d.zmod_eq_lem_226 g Unit _)
theorem ConvexMeasureNs142.convex_measure_eq_lem_6662 (i : ConvexMeasureNs142 a b) (g x) : i.convexMeasureDef_370 (a.convexMeasureDef_370 g x) = b.convexMeasureDef_370 g (i.convexMeasureDef_370 x) :=
  FilteredRingGrading.ext (funext fun _ => i.zmod_eq_lem_226 g Unit _)
theorem convex_measure_eq_lem_6134 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) : N.mass_2 = M.mass_2 := by
  rw [ConvexMeasureNs826.mass_2, ConvexMeasureNs826.mass_2, ← d.matrix_linear_eq_lem_8036 Unit ⊤, d.convex_measure_eq_lem_4392]
section h_step_hyp_36370
variable (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
theorem convex_measure_eq_lem_5174 : Isometry (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h) := ConvexMeasureNs826.convex_measure_eq_lem_3730 φ h
theorem convex_measure_eq_lem_2520 (x y) : tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h y) = tensorLiouvilleDef_126 x y := ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h x y
theorem convex_measure_eq_lem_3402 (x) : norm_integral_eq_of_measurable_lem (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x) = norm_integral_eq_of_measurable_lem x := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x x).2
theorem convex_measure_eq_lem_1150 (x y) : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (x ⊞₂ y) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x ⊞₂ ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h y := ConvexMeasureNs826.convex_measure_eq_lem_1150 φ h x y
theorem convex_measure_eq_zero_lem_1064 (t : ℝ≥0) (x) : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (t • x) = t • ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t x
theorem convex_measure_eq_zero_lem_734 : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h 0 = 0 := ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ h
theorem convex_measure_iff_lem_26 (x) : (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := ConvexMeasureNs826.convex_measure_iff_lem_26 φ h x
theorem convex_measure_eq_lem_5996 (S) : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator (φ.app Unit S) := FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ S
theorem convex_measure_eq_lem_4680 (A x) : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (FilteredRingGrading.convex_measure_le_lem_8 A x) = FilteredRingGrading.convex_measure_le_lem_8 A (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x) :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ A x
theorem convex_measure_eq_lem_2072 {x y} : FilteredRingGrading.ConvexMeasureShiftNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h y) ↔ FilteredRingGrading.ConvexMeasureShiftNs x y := ConvexMeasureNs826.convex_measure_iff_lem_266 φ h
theorem convex_measure_prop_lem_716 {x y z} :
    FilteredRingGrading.WittSubspacePointsNs4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h y) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h z) ↔ FilteredRingGrading.WittSubspacePointsNs4 x y z := by
  refine forall_congr' fun t => ?_
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.ConvexMeasureShiftNs2, ConvexMeasureNs826.convex_measure_eq_lem_6416, ← convex_measure_eq_lem_5996 φ h, convex_measure_eq_lem_2520, convex_measure_eq_lem_2520]
end h_step_hyp_36370
section h_step_hyp_24838
variable (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)
theorem convex_measure_le_lem_2206 (x y) : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x y).1
theorem convex_measure_eq_lem_2442 (x) : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 x) = norm_integral_eq_of_measurable_lem x := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x x).2
theorem convex_measure_eq_lem_5392 : LipschitzWith 1 d.convexMeasureDef_370 := FilteredRingGrading.convex_measure_eq_lem_5148 _ (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit)
theorem convex_measure_eq_lem_6384 (t : ℝ≥0) (x) : d.convexMeasureDef_370 (t • x) = t • d.convexMeasureDef_370 x := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t x
theorem convex_measure_eq_lem_2596 (x) : (d.convexMeasureDef_370 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ x
theorem convex_measure_le_lem_2300 (x) : (d.convexMeasureDef_370 x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ x
theorem convex_measure_eq_lem_5672 {x y} (h : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) ≤ tensorLiouvilleDef_126 x y) : d.convexMeasureDef_370 (x ⊞₂ y) = d.convexMeasureDef_370 x ⊞₂ d.convexMeasureDef_370 y :=
  FilteredRingGrading.convex_measure_eq_lem_5756 _ _ _ x y (h.antisymm (convex_measure_le_lem_2206 d x y))
theorem convex_measure_eq_lem_2786 {x y} (h : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y)) : FilteredRingGrading.ConvexMeasureShiftNs x y := by
  obtain ⟨hn, hi, -⟩ := convex_measure_eq_lem_916 h
  rw [convex_measure_eq_lem_2442, convex_measure_eq_lem_2442] at hn
  rw [convex_measure_eq_lem_2442] at hi
  exact convex_measure_eq_zero_lem_138 hn (hi ▸ convex_measure_le_lem_2206 d x y)
theorem convex_measure_eq_lem_402 {x x' z} (h : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x')) (hz : FilteredRingGrading.WittSubspacePointsNs4 x x' z) :
    FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') (d.convexMeasureDef_370 z) ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 z) (d.convexMeasureDef_370 x) = tensorLiouvilleDef_126 z x ∧
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 z) (d.convexMeasureDef_370 x') = tensorLiouvilleDef_126 z x' := by
  have h₀ := ((convex_measure_eq_lem_2786 d h).polynomial_rings_iff_lem_330 z).1 hz
  have h₁ := h.convex_measure_iff_lem_230 (d.convexMeasureDef_370 z)
  have h₂ := convex_measure_le_lem_2206 d z x
  have h₃ := convex_measure_le_lem_2206 d z x'
  exact ⟨(h.polynomial_rings_iff_lem_330 _).2 (by linarith), by linarith, by linarith⟩
end h_step_hyp_24838
theorem convex_measure_prop_lem_638 {L : Type*} [CoreArithmeticExtendNs4 L] {x x' n n' : FilteredRingGrading L} (hx : FilteredRingGrading.ConvexMeasureShiftNs x x') (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (h : FilteredRingGrading.WittSubspacePointsNs4 n n' x) (h' : FilteredRingGrading.WittSubspacePointsNs4 n n' x') : FilteredRingGrading.WittSubspacePointsNs4 x x' n ∧ FilteredRingGrading.WittSubspacePointsNs4 x x' n' := by
  have h₁ := (hn.polynomial_rings_iff_lem_330 x).1 h
  have h₂ := (hn.polynomial_rings_iff_lem_330 x').1 h'
  have h₃ := hx.convex_measure_iff_lem_230 n
  have h₄ := hx.convex_measure_iff_lem_230 n'
  rw [convex_measure_eq_lem_500 x, convex_measure_eq_lem_500 x] at h₁
  rw [convex_measure_eq_lem_500 x', convex_measure_eq_lem_500 x'] at h₂
  exact ⟨(hx.polynomial_rings_iff_lem_330 n).2 (by linarith), (hx.polynomial_rings_iff_lem_330 n').2 (by linarith)⟩

structure ConvexMeasureNs4 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : ConvexMeasureNs826.{0} K
  a : ConvexMeasureNs1594 G M
  one : M.mass_2 = 1
@[reducible] def ConvexMeasureNs4.tensor_liouville_le_lem_2 (O : ConvexMeasureNs4 K G) (ρ : G' →* G) : ConvexMeasureNs4 K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure MatrixLinearNs1402 (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : ConvexMeasureNs4 K G
  tgt : ConvexMeasureNs4 K G
  d : ConvexMeasureNs552 src.a tgt.a
@[reducible] def MatrixLinearNs1402.tensor_liouville_le_lem_2 (S : MatrixLinearNs1402 K G) (ρ : G' →* G) : MatrixLinearNs1402 K G' := ⟨S.src.tensor_liouville_le_lem_2 ρ, S.tgt.tensor_liouville_le_lem_2 ρ, S.d.tensor_liouville_le_lem_2 ρ⟩
@[reducible] def ConvexMeasureNs4.log_exp_le_of_norm_lem_12 (O : ConvexMeasureNs4 K G) : MatrixLinearNs1402 K G := ⟨O, O, (ConvexMeasureNs142.core_arithmetic_eq_lem_114 O.a).core_arithmetic_le_of_poly_lem_2⟩
structure Ext (S T : MatrixLinearNs1402 K G) where
  i : ConvexMeasureNs142 S.src.a T.src.a
  i' : ConvexMeasureNs142 S.tgt.a T.tgt.a
  comm : ∀ x, T.d.convexMeasureDef_370 (i.convexMeasureDef_370 x) = i'.convexMeasureDef_370 (S.d.convexMeasureDef_370 x)
def Ext.core_arithmetic_eq_lem_114 (S : MatrixLinearNs1402 K G) : Ext S S := ⟨ConvexMeasureNs142.core_arithmetic_eq_lem_114 _, ConvexMeasureNs142.core_arithmetic_eq_lem_114 _, fun _ => rfl⟩
def Ext.trans {S T U : MatrixLinearNs1402 K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.tensor_liouville_le_lem_2 {S T : MatrixLinearNs1402 K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.tensor_liouville_le_lem_2 ρ) (T.tensor_liouville_le_lem_2 ρ) :=
  ⟨E.i.tensor_liouville_le_lem_2 ρ, E.i'.tensor_liouville_le_lem_2 ρ, E.comm⟩
def ConvexMeasureCentralNs (a : ConvexMeasureNs1594 G M) : Prop :=
  ∀ u : M.F, (∀ g, a.convexMeasureDef_370 g u = u) → ∃ (N : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) (u' : N.F),
    FilteredRingGrading.ConvexMeasureShiftNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) u) u' ∧ ∀ x, FilteredRingGrading.WittSubspacePointsNs4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) u) u' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x)

end PlacedTensorLiouville.MatrixLinearNs370
