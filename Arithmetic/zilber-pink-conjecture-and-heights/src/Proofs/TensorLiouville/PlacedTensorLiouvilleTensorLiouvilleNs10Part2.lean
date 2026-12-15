module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.CoreArithmetic.CoreArithmeticNs926InjSurjStructPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
import Proofs.ConvexMeasure.ConvexMeasureNs1936CoreArithmeticLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

structure TensorLiouvilleNs10 (M N : ConvexMeasureNs826.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  matrix_linear_eq_lem_1716 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  IsSumZmodLePred8 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → ConvexMeasureNs826.matrixLinearDef_900 (app ι A) - ConvexMeasureNs826.matrixLinearDef_900 (app ι B) ≤ ConvexMeasureNs826.matrixLinearDef_900 A - ConvexMeasureNs826.matrixLinearDef_900 B
  matrix_linear_eq_lem_9968 : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem TensorLiouvilleNs10.tensor_liouville_le_of_matrix_lem_8 (π : TensorLiouvilleNs10 M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.tensorLiouvilleDef_10 t) ≤ (π.app κ B).tensorLiouvilleDef_10 t :=
  CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ((π.core_arithmetic_eq_lem_4674 t _).symm.trans_le ((π.app κ).mono (CoreArithmeticNs170.Sub.matrix_le_lem_4 t B)))
private theorem TensorLiouvilleNs10.matrix_linear_eq_lem_13568 (π : TensorLiouvilleNs10 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.matrix_linear_eq_lem_9968]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.matrix_linear_eq_lem_1716, ih]
private theorem TensorLiouvilleNs10.tensor_liouville_le_lem_150 (π : TensorLiouvilleNs10 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (sum_eq_of_has_deriv_lem A) ≤ sum_eq_of_has_deriv_lem A' := by
  unfold sum_eq_of_has_deriv_lem
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.tensor_liouville_le_of_matrix_lem_8 _ _).trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h j)))
private theorem TensorLiouvilleNs10.tensor_liouville_le_lem_272 (π : TensorLiouvilleNs10 M N) {k : ℕ} {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.matrix_linear_le_lem_2438 e e') ≤ D'.matrix_linear_le_lem_2438 e e' := by
  have hl : D'.matrix_linear_le_lem_1336 = D.matrix_linear_le_lem_1336 := by simp only [Data2.matrix_linear_le_lem_1336, hg, hR]
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 := by simp only [Data2.PolynomialRingsNs1248, hR]
  unfold Data2.matrix_linear_le_lem_2438
  rw [hl, h_eq_hyp_1778]
  refine (π.tensor_liouville_le_of_matrix_lem_8 _ _).trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ?_)
  unfold Data2.matrix_linear_le_lem_1634
  rw [π.matrix_linear_eq_lem_13568]
  refine iSup_mono fun i => ?_
  rw [π.core_arithmetic_eq_lem_4674]
  refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
  unfold Data2.polynomialRingsDef_1168
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.core_arithmetic_eq_lem_4674, hg, hR]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (π.tensor_liouville_le_lem_150 fun j => hz v _)
private theorem convex_measure_exists_lem_244 [Infinite K] {k : ℕ} (D : Data2 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data2 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  have hi : ∀ v, ConvexMeasureNs836 (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.IsMatrixLePred24, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := sum_eq_lem_1406 D ⟨D.g, D.det, D.IsMatrixLePred24, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => FilteredRingGrading.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact FilteredRingGrading.ext (funext fun a => by simp)
theorem TensorLiouvilleNs10.tensor_liouville_le_lem_258 [Infinite K] (π : TensorLiouvilleNs10 M N) {k : ℕ} (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a) ≤ (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := convex_measure_exists_lem_244 D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := convex_measure_exists_lem_244 D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.IsArtinGaloisLtPred2 a = D₁.IsArtinGaloisLtPred2 a := by simp only [Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, R₁, R₂]
  rw [← f₁, ← f₂, Data2.convex_measure_eq_lem_4358, Data2.convex_measure_eq_lem_4358, Data2.matrix_linear_eq_lem_7538 _ _ hp, Data2.matrix_linear_eq_lem_7538 _ _ hp, hi,
    π.core_arithmetic_eq_lem_4674]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (π.tensor_liouville_le_lem_272 (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem tensor_liouville_iff_lem_60 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : ι => A) = A.pow ι :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans CoreArithmeticNs170.Sub.submodule_iff_lem_6.symm

abbrev cont_measurable_norm_eq_lem (A B : M.Sub Unit) (h : B ≤ A) : ConvexMeasureNs826.{0} K := M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B h (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)
private theorem tensor_liouville_iff_lem_20 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (ConvexMeasureNs826.convexMeasureDef_906 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sum_eq_of_has_deriv_lem fun _ => A) ⊔ sum_eq_of_has_deriv_lem fun _ => B).1 := by
  rw [tensor_liouville_iff_lem_60, tensor_liouville_iff_lem_60]
  exact (congrArg (x ∈ ·.1) (CoreArithmeticNs926.core_arithmetic_eq_lem_3990 h S)).to_iff.trans CoreArithmeticNs926.matrix_linear_iff_of_matrix_lem_58
theorem abs_le_lem_580 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (cont_measurable_norm_eq_lem A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sum_eq_of_has_deriv_lem fun _ => A) ⊔ sum_eq_of_has_deriv_lem fun _ => B).1 :=
  ⟨fun ι _ => ConvexMeasureNs826.convexMeasureDef_906 h ι, fun _ _ S x => tensor_liouville_iff_lem_20 h S x⟩
def tensor_liouville_le_lem_2 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (cont_measurable_norm_eq_lem A B h).Sub ι :=
  (abs_le_lem_580 A B h).choose ι
theorem artin_galois_eq_lem_202 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : tensor_liouville_le_lem_2 A B h ι = ConvexMeasureNs826.convexMeasureDef_906 h ι :=
  OrderHom.ext _ _ <| funext fun S => CoreArithmeticNs3872.inj_eq_lem_8 <| CoreArithmeticNs170.Sub.ext fun x =>
    ((abs_le_lem_580 A B h).choose_spec ι S x).trans (tensor_liouville_iff_lem_20 h S x).symm
theorem tensor_liouville_eq_lem_782 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (tensor_liouville_le_lem_2 A B h ι S) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => A) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => B) := by
  rw [artin_galois_eq_lem_202]
  exact (ConvexMeasureNs826.convex_measure_eq_lem_1638 h S).trans (by rw [tensor_liouville_iff_lem_60, tensor_liouville_iff_lem_60])
theorem surj_eq_lem_28 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (tensor_liouville_le_lem_2 A B h ι) :=
  artin_galois_eq_lem_202 A B h ι ▸ ConvexMeasureNs826.surj_iff_lem_30 h
theorem tensor_liouville_le_lem_66 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : ConvexMeasureRingNs fun a => tensor_liouville_le_lem_2 A B h Unit (x.step a) := by
  rw [artin_galois_eq_lem_202]
  exact (ConvexMeasureNs826.convexMeasureDef_446 h x).convex_measure_eq_lem_4362
def poly_coeff_mem_lem_8 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (cont_measurable_norm_eq_lem A B h).F := (tensor_liouville_le_lem_66 A B h x).convexMeasureDef_370
theorem tensor_liouville_le_lem_74 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : poly_coeff_mem_lem_8 A B h x = ConvexMeasureNs826.convexMeasureDef_446 h x :=
  FilteredRingGrading.ext (funext fun a => by rw [poly_coeff_mem_lem_8, ConvexMeasureRingNs.convex_measure_eq_lem_1106, artin_galois_eq_lem_202]; rfl)
theorem tensor_liouville_eq_lem_628 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (poly_coeff_mem_lem_8 A B h x).integrable_integral_eq_of_tendsto_lem = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) x - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [tensor_liouville_le_lem_74]
  exact (congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (CoreArithmeticNs926.core_arithmetic_eq_lem_24488 x)).trans
    ((FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ _).trans (FilteredRingGrading.integral_le_lem_54 B A x))
private theorem tensor_liouville_eq_lem_654 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (poly_coeff_mem_lem_8 A B h.out x) (poly_coeff_mem_lem_8 A B h.out y) = dist (FilteredRingGrading.tensor_liouville_le_lem_2 B A x) (FilteredRingGrading.tensor_liouville_le_lem_2 B A y) := by
  rw [tensor_liouville_le_lem_74, tensor_liouville_le_lem_74]
  exact (congrArg₂ dist (CoreArithmeticNs926.core_arithmetic_eq_lem_24488 x) (CoreArithmeticNs926.core_arithmetic_eq_lem_24488 y)).trans
    (FilteredRingGrading.convex_measure_eq_lem_2182 _ _ _ (CoreArithmeticNs926.coreArithmeticDef_1874 h.out).map_inf _ _)
theorem tensor_liouville_le_lem_182 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (poly_coeff_mem_lem_8 A B h x) (poly_coeff_mem_lem_8 A B h y) ≤ dist x y := by
  rw [tensor_liouville_le_lem_74, tensor_liouville_le_lem_74]
  exact ((ConvexMeasureNs826.convex_measure_eq_lem_6018 h).dist_le_mul x y).trans_eq (by simp)
theorem tensor_liouville_eq_lem_324 (B : M.Sub Unit) :
    ∃ π : TensorLiouvilleNs10 M (cont_measurable_norm_eq_lem ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = tensor_liouville_le_lem_2 ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ CoreArithmeticNs170.Sub.pow ι ⊤ := fun S => by
    rw [CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510]
    exact le_top
  refine ⟨⟨fun ι _ => tensor_liouville_le_lem_2 ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [artin_galois_eq_lem_202]
    exact ConvexMeasureNs826.convex_measure_eq_lem_3156 _ (top T)
  · simp only [artin_galois_eq_lem_202]
    exact ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_30 _ t (top S)
  · simp only [tensor_liouville_eq_lem_782, tensor_liouville_iff_lem_60, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510, inf_top_eq]
    linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_right (CoreArithmeticNs170.Sub.pow ι B) hST)]
  · simp only [artin_galois_eq_lem_202]
    exact ConvexMeasureNs826.convex_measure_eq_lem_3434 _ ι
theorem tensor_liouville_eq_lem_254 (A : M.Sub Unit) : ∃ π : TensorLiouvilleNs10 (cont_measurable_norm_eq_lem A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (tensor_liouville_le_lem_2 A ⊥ bot_le ι S) = S ⊓ sum_eq_of_has_deriv_lem fun _ => A := by
  have convex_measure_eq_lem_5520 : ∀ {ι : Type} [Fintype ι] (T : (cont_measurable_norm_eq_lem A ⊥ bot_le).Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs926.InjSurjStruct (h := bot_le) T) = ConvexMeasureNs826.matrixLinearDef_900 T := fun T => by
    conv_rhs => rw [← CoreArithmeticNs926.core_arithmetic_eq_lem_15070 T]
    refine Eq.symm ((ConvexMeasureNs826.convex_measure_eq_lem_1638 _ _).trans ?_)
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, sub_zero, inf_eq_left.2 (CoreArithmeticNs926.core_arithmetic_le_lem_3298 T)]
  refine ⟨⟨fun ι _ => ⟨CoreArithmeticNs926.InjSurjStruct (h := bot_le), fun _ _ => CoreArithmeticNs926.inj_iff_lem_4.2⟩,
    fun S T => CoreArithmeticNs926.matrix_eq_lem_2522 S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (CoreArithmeticNs926.core_arithmetic_eq_of_matrix_lem_280 t S).trans (by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (convex_measure_eq_lem_5520 _) (convex_measure_eq_lem_5520 _)).le
  · have e := CoreArithmeticNs926.core_arithmetic_eq_lem_16930 (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [ConvexMeasureNs826.convex_measure_eq_lem_3434, bot_inf_eq, CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq] at e
  · rw [artin_galois_eq_lem_202]
    exact (CoreArithmeticNs926.core_arithmetic_eq_lem_16930 _).trans (by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq, tensor_liouville_iff_lem_60])
theorem tensor_liouville_le_lem_140 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist x y ≤ dist (poly_coeff_mem_lem_8 ⊤ O le_top x) (poly_coeff_mem_lem_8 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := ConvexMeasureNs1936.convex_measure_le_lem_636 x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [tensor_liouville_eq_lem_654]
  exact h O ((ConvexMeasureNs826.convex_measure_eq_lem_1920 O).trans_le hO)
theorem tensor_liouville_exists_lem_72 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : poly_coeff_mem_lem_8 A B h (c • x) = c • poly_coeff_mem_lem_8 A B h x :=
  FilteredRingGrading.ext <| funext fun a => by
    simp only [poly_coeff_mem_lem_8, ConvexMeasureRingNs.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130]
    split_ifs
    · simp only [FilteredRingGrading.convex_measure_le_lem_3048]
      split_ifs <;> simp only [artin_galois_eq_lem_202] <;>
        first | exact ConvexMeasureNs826.convex_measure_eq_lem_5424 h Unit | exact ConvexMeasureNs826.convex_measure_eq_lem_3434 h Unit
    · rfl
theorem tensor_liouville_le_lem_146 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist (poly_coeff_mem_lem_8 ⊤ O le_top (x ⊞₂ y)) (poly_coeff_mem_lem_8 ⊤ O le_top x ⊞₂ poly_coeff_mem_lem_8 ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := tensor_liouville_le_lem_140 x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := ConvexMeasureNs1936.convex_measure_le_lem_790 (tensor_liouville_le_lem_182 ⊤ O le_top) (tensor_liouville_exists_lem_72 ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := tensor_liouville_le_lem_182 ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (poly_coeff_mem_lem_8 ⊤ O le_top x) (poly_coeff_mem_lem_8 ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def TensorLiouvilleNs82 {I : Type} (𝒰 : Ultrafilter I) {M : I → ConvexMeasureNs826.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε
def TensorLiouvilleNs88 {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end ConvexMeasureNs2026
end PlacedTensorLiouville
