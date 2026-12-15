module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrix70Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58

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
  refine ⟨fun h a => h (fun b => CoreArithmeticNs170.IsSubmoduleIffPred52 fun i => (x i).step b) (fun _ _ => CoreArithmeticNs170.submodule_iff_lem_84) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (CoreArithmeticNs170.Sub.ext fun w => CoreArithmeticNs170.submodule_iff_lem_84.trans (hA b w).symm)
theorem TensorLiouvilleNs88.convex_measure_mem_lem_14 {x : ∀ i, (M i).F} {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x y') : y = y' :=
  FilteredRingGrading.ext (funext fun a => (tensor_liouville_iff_lem_44.1 h a).trans (tensor_liouville_iff_lem_44.1 h' a).symm)
theorem tensor_liouville_eventually_lem_28 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).ConvexMeasureNs78 R) : TensorLiouvilleNs82 𝒰 x :=
  FilteredRingGrading.TensorLiouvilleNs82.convex_measure_prop_lem_4 R (.of_forall fun i => (h i).convex_measure_le_lem_2782)
theorem tensor_liouville_eventually_lem_76 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, TensorLiouvilleNs82 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).convex_measure_le_lem_8 A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (FilteredRingGrading.convex_measure_iff_lem_112 _ (Finset.le_sup hj)).trans (by linarith)
theorem TensorLiouvilleNs82.mvpoly_poly_eq_lem_28 {x y : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε ∧ dist (y i) ((y i).convex_measure_le_lem_8 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (FilteredRingGrading.convex_measure_iff_lem_112 _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (FilteredRingGrading.convex_measure_iff_lem_112 _ (le_max_right A B)).trans (by linarith [hi.2])
theorem TensorLiouvilleNs82.abs_le_lem_2132 (hC : ∀ i, (M i).mass_2 ≤ C) {x : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm_integral_eq_of_measurable_lem (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : PlacedTensorLiouville.mass_2 ((M i).Sub Unit) ≤ max C 0 := by
    rw [ConvexMeasureNs826.card_lt_lem_30, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((FilteredRingGrading.convex_measure_prop_lem_1338 (x i) A).sum_le_lem_922 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).convex_measure_le_lem_8 A) + dist ((x i).convex_measure_le_lem_8 A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold norm_integral_eq_of_measurable_lem at h₁; linarith)
private theorem tensor_liouville_eq_of_tendsto_lem (hC : ∀ i, (M i).mass_2 ≤ C) {x : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) {y : M'.F}
    (h : TensorLiouvilleNs88 U x y) : y = (U.tensorLiouvilleDef_36 hC).convexMeasureDef_2 x :=
  FilteredRingGrading.ext (funext fun a => (tensor_liouville_iff_lem_44.1 h a).trans ((U.tensorLiouvilleDef_36 hC).tensor_liouville_mem_lem_18 hx a).symm)
theorem TensorLiouvilleNs82.convex_measure_exists_lem_228 (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M M') (hC : ∀ i, (M i).mass_2 ≤ C) {x : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) :
    ∃ y, TensorLiouvilleNs88 U x y :=
  ⟨(U.tensorLiouvilleDef_36 hC).convexMeasureDef_2 x, tensor_liouville_iff_lem_44.2 fun a => (U.tensorLiouvilleDef_36 hC).tensor_liouville_mem_lem_18 hx a⟩
theorem TensorLiouvilleNs88.tendsto_eq_lem_540 (hC : ∀ i, (M i).mass_2 ≤ C) {x x' : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hx' : TensorLiouvilleNs82 𝒰 x')
    {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x' y') :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (x' i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 y y')) := by
  rw [tensor_liouville_eq_of_tendsto_lem hC hx h, tensor_liouville_eq_of_tendsto_lem hC hx' h']
  exact (U.tensorLiouvilleDef_36 hC).tendsto_eq_lem_540 hx hx'
theorem TensorLiouvilleNs88.integral_le_lem (hC : ∀ i, (M i).mass_2 ≤ C) {x x' : ∀ i, (M i).F} (hx : TensorLiouvilleNs82 𝒰 x) (hx' : TensorLiouvilleNs82 𝒰 x')
    {y y' : M'.F} (h : TensorLiouvilleNs88 U x y) (h' : TensorLiouvilleNs88 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [tensor_liouville_eq_of_tendsto_lem hC hx h, tensor_liouville_eq_of_tendsto_lem hC hx' h']
  exact le_of_tendsto ((U.tensorLiouvilleDef_36 hC).tendsto_eq_lem_554 hx hx') hε
theorem TensorLiouvilleNs88.smul {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    TensorLiouvilleNs88 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine tensor_liouville_iff_lem_44.2 fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc, tensor_liouville_iff_lem_44.1 h]
  simp only [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.IsSubmoduleIffPred fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.IsSubmoduleIffPred fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem tensor_liouville_prop_lem_24 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.IsSubmoduleIffPred fun i => (x i).step a) = y.step a) :
    TensorLiouvilleNs88 U x y :=
  tensor_liouville_iff_lem_44.2 fun a => by simp only [h]; exact y.left a
theorem TensorLiouvilleNs88.convex_measure_mem_lem_424 {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {R : ℕ} (hx : ∀ i, ConvexMeasureNs836 (x i) R) (a : ℝ) :
    (U.IsSubmoduleIffPred fun i => (x i).step a) = y.step a := by
  rw [tensor_liouville_iff_lem_44.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.mono_eventually_lem_4 fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.IsSubmoduleIffPred fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.IsSubmoduleIffPred (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem TensorLiouvilleNs88.abs_lt_lem_104 {x : ∀ i, (M i).F} {y : M'.F} (h : TensorLiouvilleNs88 U x y) {R : ℕ} (hx : ∀ i, ConvexMeasureNs836 (x i) R) :
    ConvexMeasureNs836 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.convex_measure_mem_lem_424 hx]
  · exact congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).1 a)
  · exact (congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).2.1)).trans U.tensor_liouville_eq_lem_266
  · exact (congrArg U.IsSubmoduleIffPred (funext fun i => (hx i).2.2)).trans U.tensor_liouville_exists_lem_110
private theorem convex_measure_eq_lem_4358 [Infinite K] {N : ConvexMeasureNs826.{0} K} {k : ℕ} (E : Data2 N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a = (E.matrix_linear_le_lem_2438 (E.IsArtinGaloisLtPred2 a) (E.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact E.matrix_linear_eq_lem_7538 _ hp
section CMFieldProperties
variable {k : ℕ} {D : ∀ i, Data2 (M i) k} {D' : Data2 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.IsSubmoduleIffPred fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem tensor_liouville_eq_lem_578 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.IsSubmoduleIffPred fun i => sum_eq_of_has_deriv_lem fun j => A j i) = sum_eq_of_has_deriv_lem fun j => U.IsSubmoduleIffPred (A j) := by
  simp only [sum_eq_of_has_deriv_lem]
  rw [U.tensor_liouville_eq_lem_430]
  exact iInf_congr fun j => U.tensor_liouville_eq_of_matrix_lem_16 _ _
include hg hR hz
theorem tensor_liouville_eq_lem_466 (e : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).polynomialRingsDef_1168 e) = D'.polynomialRingsDef_1168 e := by
  simp only [Data2.polynomialRingsDef_1168, hg, hR]
  rw [U.tensor_liouville_eq_lem_430]
  refine iInf_congr fun v => ?_
  rw [U.matrix_eq_lem_580, tensor_liouville_eq_lem_578]
  exact congrArg _ (congrArg sum_eq_of_has_deriv_lem (funext fun j => hz v _))
theorem tensor_liouville_eq_lem_330 (e e' : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).matrix_linear_le_lem_1634 e e') = D'.matrix_linear_le_lem_1634 e e' := by
  simp only [Data2.matrix_linear_le_lem_1634]
  rw [U.tensor_liouville_eq_lem_478]
  exact iSup_congr fun j => by rw [U.matrix_eq_lem_580, tensor_liouville_eq_lem_466 hg hR hz]
theorem tensor_liouville_eq_lem_572 (e e' : ℕ) : (U.IsSubmoduleIffPred fun i => (D i).matrix_linear_le_lem_2438 e e') = D'.matrix_linear_le_lem_2438 e e' := by
  have h_eq_hyp_1778 : ∀ i, (D i).PolynomialRingsNs1248 = D'.PolynomialRingsNs1248 := fun i => by simp only [Data2.PolynomialRingsNs1248, hR]
  have hl : ∀ i, (D i).matrix_linear_le_lem_1336 = D'.matrix_linear_le_lem_1336 := fun i => by simp only [Data2.matrix_linear_le_lem_1336, hg, hR]
  have h : ∀ i, (D i).matrix_linear_le_lem_2438 e e' = ((D i).matrix_linear_le_lem_1634 (min e (2 * D'.PolynomialRingsNs1248 + 1)) (e' + 2 * D'.PolynomialRingsNs1248)).tensorLiouvilleDef_10
      (matrixCoeffDef_6 D'.matrix_linear_le_lem_1336 e' (e' + 2 * D'.PolynomialRingsNs1248)) := fun i => by simp only [Data2.matrix_linear_le_lem_2438]; rw [hl i, h_eq_hyp_1778 i]
  rw [funext h, U.tensor_liouville_eq_of_matrix_lem_16, tensor_liouville_eq_lem_330 hg hR hz]; rfl
theorem tensor_liouville_eq_lem_480 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.IsSubmoduleIffPred fun i => ((D i).matrixLinearDef_38.convex_measure_eq_lem_120 p).step a) = (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a := by
  have hidx : ∀ i, (D i).IsArtinGaloisLtPred2 a = D'.IsArtinGaloisLtPred2 a := fun i => by simp only [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, hR]
  have h : ∀ i, ((D i).matrixLinearDef_38.convex_measure_eq_lem_120 p).step a = ((D i).matrix_linear_le_lem_2438 (D'.IsArtinGaloisLtPred2 a) (D'.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) :=
    fun i => by rw [convex_measure_eq_lem_4358 _ hp, hidx]
  rw [funext h, U.matrix_eq_lem_580, tensor_liouville_eq_lem_572 hg hR hz, convex_measure_eq_lem_4358 _ hp]
end CMFieldProperties
end PlacedTensorLiouville.ConvexMeasureNs2026
