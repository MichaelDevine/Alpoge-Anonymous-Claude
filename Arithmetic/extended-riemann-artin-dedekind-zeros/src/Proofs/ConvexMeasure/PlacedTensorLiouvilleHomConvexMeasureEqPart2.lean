module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart60
import Proofs.MatrixLinear.PlacedTensorLiouvilleHomMatrixLinearEqPart3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1758
set_option linter.unusedSectionVars false
private theorem convex_measure_eq_lem_6040 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b]
private theorem tendsto_eq_lem_616 (x y : ConvexMeasureNs1758 Λ M) :
    Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 (x.1 s) (y.1 s)) cofinite (𝓝 (ConvexMeasureNs2062.convexMeasureDef_34 x y)) := by
  simp only [convex_measure_eq_lem_6040, core_arithmetic_eq_lem_11058]
  exact ((tendsto_eq_lem_8 x y).const_mul 2).const_sub _
section Hom
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
include hφ in
theorem convex_measure_eq_lem_2628 (x : ConvexMeasureNs1758 Λ M) : IsConvexMeasureExistsPred124 Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, MatrixLinearHomNs.matrix_linear_prop_lem_1906 φ hφ h⟩
def hom : ConvexMeasureNs1758 Λ M →o ConvexMeasureNs1758 Λ N := ⟨fun x => ⟨_, convex_measure_eq_lem_2628 φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem convex_measure_eq_lem_6240 (x : ConvexMeasureNs1758 Λ M) : val (hom φ hφ x) = val x :=
  (core_arithmetic_eq_lem_11058 OnePoint.infty _).symm.trans <| (hφ _).trans (core_arithmetic_eq_lem_11058 _ x)
theorem convex_measure_eq_lem_3114 : hom φ hφ (⊤ : ConvexMeasureNs1758 Λ M) = ⊤ :=
  ConvexMeasureNs1758.ext fun s => ((congrArg (φ.app Unit) (convex_measure_eq_lem_468 s)).trans φ.matrix_linear_eq_lem_13016).trans (convex_measure_eq_lem_468 s).symm
theorem convex_measure_eq_lem_4958 (x y : ConvexMeasureNs1758 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (tendsto_eq_lem_8 _ _) ?_))
  rw [convex_measure_eq_lem_6240]
  refine (tendsto_eq_lem_8 x y).congr fun s => ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.matrix_linear_eq_lem_1646]; exact (hφ _).symm
theorem convex_measure_eq_lem_4948 (x y : ConvexMeasureNs1758 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have h₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (hom φ hφ x) (hom φ hφ y)
  have h₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x y
  rw [← convex_measure_eq_lem_4958, convex_measure_eq_lem_6240, convex_measure_eq_lem_6240, convex_measure_eq_lem_6240] at h₁
  linarith [convex_measure_eq_lem_6240 φ hφ (x ⊔ y)]
theorem convex_measure_le_lem_2832 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (hom φ hφ x) ≤ matrix_linear_le_lem_12 x :=
  MatrixLinearHomNs.matrix_linear_le_lem_882 fun _ _ 𝔟 h => ⟨𝔟.hom φ, MatrixLinearHomNs.matrix_linear_prop_lem_1906 φ hφ h, (𝔟.convex_measure_iff_lem_358 φ hφ).2.2.le⟩
private theorem convex_measure_eq_lem_4962 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.convex_measure_iff_lem_358 φ hφ).2.1.2 h) :=
  ConvexMeasureNs1758.ext fun s => (MatrixLinearHomNs.matrix_linear_eq_lem_4724 φ hφ 𝔟 f s).symm
theorem convex_measure_eq_lem_1708 (s : OnePoint K) (z : M.F) (x : ConvexMeasureNs1758 Λ M) : convex_measure_le_lem_46 s (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z) (hom φ hφ x) = convex_measure_le_lem_46 s z x := by
  rw [← one_mul (convex_measure_le_lem_46 s z x)]
  exact MatrixLinearHomNs.matrix_linear_eq_of_mono_lem_4 (hom φ hφ).mono (convex_measure_eq_lem_6240 φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [convex_measure_eq_lem_4962, convex_measure_eq_lem_1518, MatrixLinearHomNs.matrix_linear_eq_lem_4730, one_mul]) x
end Hom
section h_step_hyp_48266
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem convex_measure_eq_lem_2660 (x : ConvexMeasureNs1758 Λ M) : IsConvexMeasureExistsPred124 Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MatrixLinearHomNs.matrix_linear_eq_lem_6610 γ h⟩
def convexMeasureDef_72 (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758 Λ M := ⟨fun s => x.1 (γ • s), convex_measure_eq_lem_2660 γ x⟩
def artin_galois_eq_zero_of_mvpoly_poly_lem_20 : ConvexMeasureNs1758 Λ M ≃o ConvexMeasureNs1758 Λ M where
  toFun := convexMeasureDef_72 γ
  invFun := convexMeasureDef_72 γ⁻¹
  left_inv x := ConvexMeasureNs1758.ext fun s => by simp [convexMeasureDef_72]
  right_inv x := ConvexMeasureNs1758.ext fun s => by simp [convexMeasureDef_72]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [convexMeasureDef_72] using h (γ⁻¹ • s), fun h s => h _⟩
theorem convex_measure_eq_lem_2806 (x : ConvexMeasureNs1758 Λ M) : val (artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x) = val x :=
  (core_arithmetic_eq_lem_11058 OnePoint.infty _).symm.trans (core_arithmetic_eq_lem_11058 _ x)
private theorem convex_measure_le_lem_88 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (convexMeasureDef_72 γ x) ≤ matrix_linear_le_lem_12 x :=
  MatrixLinearHomNs.matrix_linear_le_lem_882 fun _ _ 𝔟 h => ⟨_, MatrixLinearHomNs.matrix_linear_eq_lem_6610 γ h, (𝔟.convex_measure_iff_lem_18 _).2.2.le⟩
theorem convex_measure_le_lem_2198 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x) = matrix_linear_le_lem_12 x :=
  (convex_measure_le_lem_88 γ x).antisymm <| (congrArg matrix_linear_le_lem_12 ((artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).symm_apply_apply x)).symm.trans_le (convex_measure_le_lem_88 γ⁻¹ _)
private theorem convex_measure_eq_lem_2106 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (MatrixLinearHomNs.mvpolyPolyDef_18 Λ f γ)) ((𝔟.convex_measure_iff_lem_18 _).2.1.2 h) :=
  ConvexMeasureNs1758.ext fun s => (MatrixLinearHomNs.matrix_linear_eq_lem_2672 γ 𝔟 f s).symm
theorem convex_measure_eq_lem_2664 (s : OnePoint K) (z : M.F) (x : ConvexMeasureNs1758 Λ M) : convex_measure_le_lem_46 s z (artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x) = convex_measure_le_lem_46 (γ • s) z x := by
  rw [← one_mul (convex_measure_le_lem_46 (γ • s) z x)]
  exact MatrixLinearHomNs.matrix_linear_eq_of_mono_lem_4 (artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).monotone (convex_measure_eq_lem_2806 γ) zero_le_one
    (fun f 𝔟 h => by rw [convex_measure_eq_lem_2106, convex_measure_eq_lem_1518, MatrixLinearHomNs.matrix_linear_eq_lem_4080, one_mul]) x
end h_step_hyp_48266
theorem convex_measure_eq_lem_3694 (x : ConvexMeasureNs1758 Λ M) : IsConvexMeasureExistsPred124 Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MatrixLinearHomNs.zmod_eq_lem_698 h⟩
theorem convex_measure_eq_lem_3634 (x : ConvexMeasureNs1758 Λ M) : IsConvexMeasureExistsPred124 Λ fun s => x.1 (Λ.matrix_linear_exists_of_poly_lem 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, MatrixLinearHomNs.core_arithmetic_prop_lem_3970 h⟩
def convexMeasureDef_640 (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758 Λ M := ⟨fun s => x.1 (Λ.up 1 s), convex_measure_eq_lem_3694 x⟩
def convexMeasureDef_348 (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758 Λ M := ⟨fun s => x.1 (Λ.matrix_linear_exists_of_poly_lem 1 s), convex_measure_eq_lem_3634 x⟩
def convexMeasureDef_12 : ConvexMeasureNs1758 Λ M ≃o ConvexMeasureNs1758 Λ M where
  toFun := convexMeasureDef_640
  invFun := convexMeasureDef_348
  left_inv x := ConvexMeasureNs1758.ext fun s => by simp [convexMeasureDef_640, convexMeasureDef_348, ConvexMeasureNs412.abs_eq_lem_736]
  right_inv x := ConvexMeasureNs1758.ext fun s => by simp [convexMeasureDef_640, convexMeasureDef_348, ConvexMeasureNs412.abs_eq_lem_716]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [convexMeasureDef_640, ConvexMeasureNs412.abs_eq_lem_736] using h (Λ.matrix_linear_exists_of_poly_lem 1 s), fun h s => h _⟩
theorem convex_measure_eq_lem_6472 (x : ConvexMeasureNs1758 Λ M) (s : OnePoint K) : (convexMeasureDef_12 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem convex_measure_eq_lem_1388 (x : ConvexMeasureNs1758 Λ M) : val (convexMeasureDef_12 x) = val x :=
  (core_arithmetic_eq_lem_11058 OnePoint.infty _).symm.trans (core_arithmetic_eq_lem_11058 _ x)
theorem convex_measure_eq_lem_5776 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (convexMeasureDef_12 x) = Λ.q * matrix_linear_le_lem_12 x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using MatrixLinearHomNs.matrix_linear_le_lem_2414 (y := convexMeasureDef_12 x) one_ne_zero hq fun _ f 𝔟 h =>
      ⟨f, 𝔟.pull Λ, MatrixLinearHomNs.zmod_eq_lem_698 h, le_of_eq (by rw [(𝔟.combinatorics_graph_eq_lem_660 Λ).2.2]; push_cast; ring)⟩
  · simpa using MatrixLinearHomNs.matrix_linear_le_lem_2414 (x := convexMeasureDef_12 x) hq one_ne_zero fun _ f 𝔟 h =>
      ⟨f + 1, 𝔟, by simpa [convex_measure_eq_lem_6472, ConvexMeasureNs412.abs_eq_lem_736] using MatrixLinearHomNs.core_arithmetic_prop_lem_3970 h,
        by rw [MatrixLinearHomNs.matrix_linear_ne_zero_lem_368]; simp⟩
private theorem convex_measure_eq_lem_2224 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    convexMeasureDef_12 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h) :=
  ConvexMeasureNs1758.ext fun s => (MatrixLinearHomNs.matrix_linear_eq_lem_7602 𝔟 f s).symm
theorem convex_measure_eq_lem_762 (s : OnePoint K) (z : M.F) (x : ConvexMeasureNs1758 Λ M) :
    convex_measure_le_lem_46 s ((Λ.q : ℝ≥0) • z) (convexMeasureDef_12 x) = Λ.q * convex_measure_le_lem_46 (Λ.up 1 s) z x :=
  MatrixLinearHomNs.matrix_linear_eq_of_mono_lem_4 convexMeasureDef_12.monotone convex_measure_eq_lem_1388 (Nat.cast_nonneg _) (fun f 𝔟 h => by rw [convex_measure_eq_lem_2224, convex_measure_eq_lem_1518, MatrixLinearHomNs.core_arithmetic_eq_lem_19176]) x
section ConvexMeasureNs2184
variable {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)
theorem tendsto_eq_lem_138 : ∃ F : ConvexMeasureNs1758 Λ M →o ConvexMeasureNs1758 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 ((F x).1 s) (d.matrixLinearDef_1292 Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using MatrixLinearHomNs.tendsto_eq_lem_122 (Λ := Λ) d
  refine ⟨⟨c, fun x y h => MatrixLinearHomNs.matrix_linear_le_of_tendsto_lem_4 (hc x) (hc y) fun s => (d.matrixLinearDef_1292 Unit).mono (h s)⟩,
    fun x => MatrixLinearHomNs.matrix_linear_eq_of_tendsto_lem_16 (hc x) fun s => (d.matrix_linear_eq_lem_8036 Unit _).trans (core_arithmetic_eq_lem_11058 s x), ?_, hc⟩
  exact MatrixLinearHomNs.schemes_curves_le_of_scheme_lem_102 (hc ⊤) (by simp [convex_measure_eq_lem_468, d.convex_measure_eq_lem_4392, ConvexMeasureNs2062.convex_measure_eq_zero_lem_548])
def core_arithmetic_le_of_poly_lem_2 : ConvexMeasureNs1758 Λ M →o ConvexMeasureNs1758 Λ N := (tendsto_eq_lem_138 d).choose
theorem convex_measure_eq_lem_3512 (x : ConvexMeasureNs1758 Λ M) : val (core_arithmetic_le_of_poly_lem_2 d x) = val x := (tendsto_eq_lem_138 (Λ := Λ) d).choose_spec.1 x
theorem tendsto_eq_lem_520 : core_arithmetic_le_of_poly_lem_2 d (⊤ : ConvexMeasureNs1758 Λ M) = ⊤ := (tendsto_eq_lem_138 (Λ := Λ) d).choose_spec.2.1
theorem tendsto_eq_lem_218 (x : ConvexMeasureNs1758 Λ M) :
    Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 ((core_arithmetic_le_of_poly_lem_2 d x).1 s) (d.matrixLinearDef_1292 Unit (x.1 s))) cofinite (𝓝 0) :=
  (tendsto_eq_lem_138 (Λ := Λ) d).choose_spec.2.2 x
theorem convex_measure_eq_lem_6988 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    core_arithmetic_le_of_poly_lem_2 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.core_arithmetic_le_of_poly_lem_2 d) (𝔟.tendsto_le_lem_58 d h).1 :=
  MatrixLinearHomNs.schemes_curves_le_of_scheme_lem_102 (tendsto_eq_lem_218 d _) (MatrixLinearHomNs.tendsto_eq_lem_594 d h f)
theorem convex_measure_le_lem_4288 (x : ConvexMeasureNs1758 Λ M) : matrix_linear_le_lem_12 (core_arithmetic_le_of_poly_lem_2 d x) ≤ matrix_linear_le_lem_12 x := by
  refine MatrixLinearHomNs.matrix_linear_le_lem_882 fun ε f 𝔟 hn => ⟨𝔟.core_arithmetic_le_of_poly_lem_2 d, ⟨(𝔟.tendsto_le_lem_58 d hn.1).1, ?_⟩, (𝔟.tendsto_le_lem_58 d hn.1).2.2.1⟩
  have hg := ((tendsto_eq_lem_218 d x).add_const ε).add (MatrixLinearHomNs.tendsto_eq_lem_594 (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (convex_measure_iff_lem_326 (core_arithmetic_le_of_poly_lem_2 d x) (gen Λ f _ (𝔟.tendsto_le_lem_58 d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (tendsto_eq_lem_616 _ _) hg fun t => ?_
  have h₁ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 ((core_arithmetic_le_of_poly_lem_2 d x).1 t) (d.matrixLinearDef_1292 Unit (x.1 t)) ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f t)
  have h₂ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (d.matrixLinearDef_1292 Unit (x.1 t)) (d.matrixLinearDef_1292 Unit (𝔟.at Λ f t)) ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f t)
  have h₃ := (MatrixLinearHomNs.matrix_linear_le_lem_846 d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := ConvexMeasureNs2062.convex_measure_le_lem_2826 (d.matrixLinearDef_1292 Unit (𝔟.at Λ f t)) ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f t)
  show ConvexMeasureNs2062.convexMeasureDef_34 ((core_arithmetic_le_of_poly_lem_2 d x).1 t) ((𝔟.core_arithmetic_le_of_poly_lem_2 d).at Λ f t) ≤ _
  linarith
end ConvexMeasureNs2184
end ConvexMeasureNs1758
end ConvexMeasureNs2026
end PlacedTensorLiouville
