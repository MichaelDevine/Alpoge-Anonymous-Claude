module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrix70
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart27

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
open CoreArithmeticNs3666
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {M' : ConvexMeasureNs826.{0} K}
  {U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M'} {C : ℝ}

theorem tensor_liouville_iff_lem_44 {x : ∀ i, (M i).F} {y : M'.F} :
    TensorLiouvilleNs88 U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.IsSubmoduleIffPred fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => CoreArithmeticNs170.IsTensorLiouvilleIffPred4 fun i => (x i).step b) fun _ _ => CoreArithmeticNs170.tensor_liouville_iff_lem_22, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => CoreArithmeticNs170.IsTensorLiouvilleIffPred4 (M := fun i => (M i).toCoreArithmeticNs170) fun i => (x i).step b :=
    funext fun b => CoreArithmeticNs170.Sub.ext fun w => (hA b w).trans CoreArithmeticNs170.tensor_liouville_iff_lem_22.symm
  exact h a

theorem TensorLiouvilleNs88.convex_measure_mem_lem_14 {x : ∀ i, (M i).F} {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x y') : y = y' :=
  FilteredRingGrading.ext (funext fun a => (tensor_liouville_iff_lem_44.1 h a).trans (tensor_liouville_iff_lem_44.1 h' a).symm)

theorem tensor_liouville_eventually_lem_28 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).ConvexMeasureNs78 R) : TensorLiouvilleNs82 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).convex_measure_le_lem_2782, dist_self]; exact hε.le⟩

theorem tensor_liouville_eventually_lem_76 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, TensorLiouvilleNs82 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).convex_measure_le_lem_8 A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [FilteredRingGrading.convex_measure_iff_lem_112 (x j i) (Finset.le_sup (f := A) hj)]

theorem TensorLiouvilleNs82.mvpoly_poly_eq_lem_28 {x y : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε ∧ dist (y i) ((y i).convex_measure_le_lem_8 A) ≤ ε := by
  obtain ⟨A, hA⟩ := tensor_liouville_eventually_lem_76 Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem TensorLiouvilleNs82.abs_le_lem_2132 (hC : ∀ i, (M i).mass_2 ≤ C) {x : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm_integral_eq_of_measurable_lem (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).convex_measure_le_lem_8 A) _).trans (add_le_add hi ?_)⟩
  exact ((FilteredRingGrading.convex_measure_prop_lem_1338 (x i) A).sum_le_lem_922 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem TensorLiouvilleNs82.convex_measure_exists_lem_228 (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M') (hC : ∀ i, (M i).mass_2 ≤ C) {x : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) :
    ∃ y, TensorLiouvilleNs88 U x y := by
  obtain ⟨lim, h⟩ := (U.tensorLiouvilleDef_36 hC).core_arithmetic_eq_lem_13310 C hC
  exact ⟨lim x, tensor_liouville_iff_lem_44.2 (h x x (hx.mvpoly_poly_eq_lem_28 hx)).2.2⟩

theorem TensorLiouvilleNs88.tendsto_eq_lem_540 (hC : ∀ i, (M i).mass_2 ≤ C) {x x' : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hx' : TensorLiouvilleNs82 𝒰 x')
    {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x' y') :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (x' i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 y y')) := by
  obtain ⟨lim, hlim⟩ := (U.tensorLiouvilleDef_36 hC).core_arithmetic_eq_lem_13310 C hC
  rw [h.convex_measure_mem_lem_14 (tensor_liouville_iff_lem_44.2 (hlim x x (hx.mvpoly_poly_eq_lem_28 hx)).2.2), h'.convex_measure_mem_lem_14 (tensor_liouville_iff_lem_44.2 (hlim x' x' (hx'.mvpoly_poly_eq_lem_28 hx')).2.2),
    (hlim x x' (hx.mvpoly_poly_eq_lem_28 hx')).1]
  obtain ⟨B, hB⟩ := hx.abs_le_lem_2132 hC
  obtain ⟨B', hB'⟩ := hx'.abs_le_lem_2132 hC
  refine tendsto_eq_lem_214 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (abs_le_lem_606 _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (convex_measure_eq_zero_lem_728 _) ((convex_measure_eq_zero_lem_728 _).trans hi.1)

theorem TensorLiouvilleNs88.integral_le_lem (hC : ∀ i, (M i).mass_2 ≤ C) {x x' : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hx' : TensorLiouvilleNs82 𝒰 x')
    {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_eq_lem_540 hC hx hx h).add (h'.tendsto_eq_lem_540 hC hx' hx' h')).sub
    ((h.tendsto_eq_lem_540 hC hx hx' h').const_mul 2)).sqrt
  simp only [convex_measure_eq_zero_lem_266, ← abs_le_lem_16, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem TensorLiouvilleNs88.smul {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    TensorLiouvilleNs88 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine tensor_liouville_iff_lem_44.2 fun a => ?_
  simp only [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
  rw [tensor_liouville_iff_lem_44.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem tensor_liouville_prop_lem_24 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.IsSubmoduleIffPred fun i => (x i).step a) = y.step a) :
    TensorLiouvilleNs88 U x y := tensor_liouville_iff_lem_44.2 fun a => by simpa only [h] using y.left a

theorem TensorLiouvilleNs88.convex_measure_mem_lem_424 {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {R : ℕ} (hx : ∀ i, ConvexMeasureNs836 (x i) R) (a : ℝ) :
    (U.IsSubmoduleIffPred fun i => (x i).step a) = y.step a := by
  rw [tensor_liouville_iff_lem_44.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.mono_eventually_lem_4 fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.mono_eventually_lem_4 fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem TensorLiouvilleNs88.abs_lt_lem_104 {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {R : ℕ} (hx : ∀ i, ConvexMeasureNs836 (x i) R) :
    ConvexMeasureNs836 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.convex_measure_mem_lem_424 hx, ← h.convex_measure_mem_lem_424 hx]
    exact congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).1 a)
  · rw [← h.convex_measure_mem_lem_424 hx, ← U.tensor_liouville_eq_lem_266]
    exact congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).2.1)
  · rw [← h.convex_measure_mem_lem_424 hx, ← U.tensor_liouville_exists_lem_110]
    exact congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).2.2)

section CMFieldProperties
variable {k : ℕ} {D : ∀ i, Data2 (M i) k} {D' : Data2 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.IsSubmoduleIffPred fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem tensor_liouville_eq_lem_578 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.IsSubmoduleIffPred fun i => sum_eq_of_has_deriv_lem fun j => A j i) = sum_eq_of_has_deriv_lem fun j => U.IsSubmoduleIffPred (A j) := by
  simp only [sum_eq_of_has_deriv_lem, U.tensor_liouville_eq_lem_430]
  exact iInf_congr fun j => U.tensor_liouville_eq_of_matrix_lem_16 _ (A j)

include hg hR hz
theorem tensor_liouville_eq_lem_466 (e : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).polynomialRingsDef_1168 e) = D'.polynomialRingsDef_1168 e := by
  simp only [Data2.polynomialRingsDef_1168, hg, hR, U.tensor_liouville_eq_lem_430, U.matrix_eq_lem_580, tensor_liouville_eq_lem_578, hz]
theorem tensor_liouville_eq_lem_330 (e e' : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).matrix_linear_le_lem_1634 e e') = D'.matrix_linear_le_lem_1634 e e' := by
  simp only [Data2.matrix_linear_le_lem_1634, U.tensor_liouville_eq_lem_478, U.matrix_eq_lem_580, tensor_liouville_eq_lem_466 hg hR hz]
theorem tensor_liouville_eq_lem_572 (e e' : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).matrix_linear_le_lem_2438 e e') = D'.matrix_linear_le_lem_2438 e e' := by
  have key : ∀ i, (D i).matrix_linear_le_lem_2438 e e' = ((D i).matrix_linear_le_lem_1634 (min e (2 * D'.PolynomialRingsNs1248 + 1)) (e' + 2 * D'.PolynomialRingsNs1248)).tensorLiouvilleDef_10
      (matrixCoeffDef_6 D'.matrix_linear_le_lem_1336 e' (e' + 2 * D'.PolynomialRingsNs1248)) := fun i => by
    have h₁ : (D i).PolynomialRingsNs1248 = D'.PolynomialRingsNs1248 := by rw [Data2.PolynomialRingsNs1248, hR, Data2.PolynomialRingsNs1248]
    have h₂ : (D i).matrix_linear_le_lem_1336 = D'.matrix_linear_le_lem_1336 := by rw [Data2.matrix_linear_le_lem_1336, hg, hR, Data2.matrix_linear_le_lem_1336]
    rw [Data2.matrix_linear_le_lem_2438, h₂, h₁]
  simp only [key, U.tensor_liouville_eq_of_matrix_lem_16, tensor_liouville_eq_lem_330 hg hR hz]
  rfl
theorem tensor_liouville_eq_lem_480 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.IsSubmoduleIffPred fun i => ((D i).matrixLinearDef_38.convex_measure_eq_lem_120 p).step a) = (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a := by
  have idx : ∀ i, (D i).IsArtinGaloisLtPred2 a = D'.IsArtinGaloisLtPred2 a := fun i => by rw [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, hR, Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248]
  simp only [Data2.convex_measure_eq_lem_4358, idx, Data2.matrix_linear_eq_lem_7538 _ _ hp, U.matrix_eq_lem_580, tensor_liouville_eq_lem_572 hg hR hz]
end CMFieldProperties

end PlacedTensorLiouville.ConvexMeasureNs2026
