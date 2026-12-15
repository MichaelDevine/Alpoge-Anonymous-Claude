module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
import Proofs.CoreArithmetic.CoreArithmeticNs926InjSurjStruct
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
import Proofs.ConvexMeasure.ConvexMeasureNs1936ConvexMeasureLe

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
  CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ((π.core_arithmetic_eq_lem_4674 t _).ge.trans ((π.app κ).mono (CoreArithmeticNs170.Sub.matrix_le_lem_4 t B)))
private theorem TensorLiouvilleNs10.matrix_linear_eq_lem_13568 (π : TensorLiouvilleNs10 M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.matrix_linear_eq_lem_1716 (π.matrix_linear_eq_lem_9968 ι)
private theorem TensorLiouvilleNs10.tensor_liouville_le_lem_150 (π : TensorLiouvilleNs10 M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (sum_eq_of_has_deriv_lem A) ≤ sum_eq_of_has_deriv_lem A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.tensor_liouville_le_of_matrix_lem_8 _ _).trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h j)))
private theorem TensorLiouvilleNs10.tensor_liouville_le_lem_272 (π : TensorLiouvilleNs10 M N) {k : ℕ} {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.matrix_linear_le_lem_2438 e e') ≤ D'.matrix_linear_le_lem_2438 e e' := by
  have artinGaloisDef_1432 : ∀ e, π.app _ (D.polynomialRingsDef_1168 e) ≤ D'.polynomialRingsDef_1168 e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.core_arithmetic_eq_lem_4674 _ _).trans_le ?_)
    rw [hg, hR]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (π.tensor_liouville_le_lem_150 fun j => hz v _)
  have h_step_hyp_6720 : ∀ e e', π.app _ (D.matrix_linear_le_lem_1634 e e') ≤ D'.matrix_linear_le_lem_1634 e e' := fun e e' =>
    (π.matrix_linear_eq_lem_13568 _).trans_le (iSup_mono fun i => (π.core_arithmetic_eq_lem_4674 _ _).trans_le (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (artinGaloisDef_1432 e)))
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 := by rw [Data2.PolynomialRingsNs1248, Data2.PolynomialRingsNs1248, hR]
  have hl : D'.matrix_linear_le_lem_1336 = D.matrix_linear_le_lem_1336 := by rw [Data2.matrix_linear_le_lem_1336, Data2.matrix_linear_le_lem_1336, hg, hR]
  rw [Data2.matrix_linear_le_lem_2438, Data2.matrix_linear_le_lem_2438, h_eq_hyp_1778, hl]
  exact (π.tensor_liouville_le_of_matrix_lem_8 _ _).trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h_step_hyp_6720 _ _))
private theorem convex_measure_exists_lem_244 [Infinite K] {k : ℕ} (D : Data2 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data2 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using sum_eq_lem_1406 D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem TensorLiouvilleNs10.tensor_liouville_le_lem_258 [Infinite K] (π : TensorLiouvilleNs10 M N) {k : ℕ} (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a) ≤ (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a := by
  obtain ⟨E, IsPolynomialRingsExistsPred178, MatrixLinearNs2828, h_step_hyp_8062, h_step_hyp_5178⟩ := convex_measure_exists_lem_244 D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', h_step_hyp_4574, h_step_hyp_45834, h_step_hyp_35340, h_step_hyp_23328⟩ := convex_measure_exists_lem_244 D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := h_step_hyp_35340.trans h_step_hyp_8062.symm
  have idx : E'.IsArtinGaloisLtPred2 a = E.IsArtinGaloisLtPred2 a := by rw [Data2.IsArtinGaloisLtPred2, Data2.IsArtinGaloisLtPred2, Data2.PolynomialRingsNs1248, Data2.PolynomialRingsNs1248, hR]
  rw [← h_step_hyp_5178, ← h_step_hyp_23328, Data2.convex_measure_eq_lem_4358, Data2.convex_measure_eq_lem_4358, idx, Data2.matrix_linear_eq_lem_7538 _ _ hp, Data2.matrix_linear_eq_lem_7538 _ _ hp, π.core_arithmetic_eq_lem_4674]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (π.tensor_liouville_le_lem_272 (by rw [IsPolynomialRingsExistsPred178, h_step_hyp_4574, hg]) hR (by rwa [MatrixLinearNs2828, h_step_hyp_45834]) _ _)

abbrev cont_measurable_norm_eq_lem (A B : M.Sub Unit) (h : B ≤ A) : ConvexMeasureNs826.{0} K := M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B h (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)
private theorem tensor_liouville_iff_lem_60 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : ι => A) = A.pow ι :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans CoreArithmeticNs170.Sub.submodule_iff_lem_6.symm
private theorem tensor_liouville_iff_lem_20 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (ConvexMeasureNs826.convexMeasureDef_906 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sum_eq_of_has_deriv_lem fun _ => A) ⊔ sum_eq_of_has_deriv_lem fun _ => B).1 := by
  rw [tensor_liouville_iff_lem_60, tensor_liouville_iff_lem_60, ← CoreArithmeticNs926.core_arithmetic_eq_lem_16930 (h := h), CoreArithmeticNs926.core_arithmetic_iff_lem_680]
  rfl
theorem abs_le_lem_580 (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (cont_measurable_norm_eq_lem A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ sum_eq_of_has_deriv_lem fun _ => A) ⊔ sum_eq_of_has_deriv_lem fun _ => B).1 :=
  ⟨ConvexMeasureNs826.convexMeasureDef_906 h, fun _ _ => tensor_liouville_iff_lem_20 h⟩
def tensor_liouville_le_lem_2 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (cont_measurable_norm_eq_lem A B h).Sub ι :=
  (abs_le_lem_580 A B h).choose ι
theorem artin_galois_eq_lem_202 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : tensor_liouville_le_lem_2 A B h ι = ConvexMeasureNs826.convexMeasureDef_906 h ι :=
  OrderHom.ext _ _ (funext fun S => CoreArithmeticNs3872.inj_eq_lem_8 (CoreArithmeticNs170.Sub.ext fun x =>
    ((abs_le_lem_580 A B h).choose_spec ι S x).trans (tensor_liouville_iff_lem_20 h S x).symm))
theorem tensor_liouville_eq_lem_782 (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (tensor_liouville_le_lem_2 A B h ι S) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => A) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => B) := by
  rw [artin_galois_eq_lem_202, tensor_liouville_iff_lem_60, tensor_liouville_iff_lem_60]
  exact ConvexMeasureNs826.convex_measure_eq_lem_1638 h S
theorem surj_eq_lem_28 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (tensor_liouville_le_lem_2 A B h ι) := by
  rw [artin_galois_eq_lem_202]
  exact ConvexMeasureNs826.surj_iff_lem_30 h
theorem tensor_liouville_le_lem_66 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : ConvexMeasureRingNs fun a => tensor_liouville_le_lem_2 A B h Unit (x.step a) := by
  rw [artin_galois_eq_lem_202]
  exact (ConvexMeasureNs826.convexMeasureDef_446 h x).convex_measure_eq_lem_4362
def poly_coeff_mem_lem_8 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (cont_measurable_norm_eq_lem A B h).F := (tensor_liouville_le_lem_66 A B h x).convexMeasureDef_370
theorem tensor_liouville_le_lem_74 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : poly_coeff_mem_lem_8 A B h x = ConvexMeasureNs826.convexMeasureDef_446 h x :=
  FilteredRingGrading.ext (funext fun a => congrArg (fun r => r (x.step a)) (artin_galois_eq_lem_202 A B h Unit))
theorem tensor_liouville_eq_lem_628 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (poly_coeff_mem_lem_8 A B h x).integrable_integral_eq_of_tendsto_lem = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) x - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [tensor_liouville_le_lem_74, ← FilteredRingGrading.integral_le_lem_54]
  exact (congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (CoreArithmeticNs926.core_arithmetic_eq_lem_24488 x)).trans (FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ _)
theorem tensor_liouville_le_lem_182 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (poly_coeff_mem_lem_8 A B h x) (poly_coeff_mem_lem_8 A B h y) ≤ dist x y := by
  rw [tensor_liouville_le_lem_74, tensor_liouville_le_lem_74]
  exact ((ConvexMeasureNs826.convex_measure_eq_lem_6018 h).dist_le_mul x y).trans_eq (by simp)
theorem tensor_liouville_eq_lem_324 (B : M.Sub Unit) :
    ∃ π : TensorLiouvilleNs10 M (cont_measurable_norm_eq_lem ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = tensor_liouville_le_lem_2 ⊤ B le_top ι := by
  refine ⟨{
    app := ConvexMeasureNs826.convexMeasureDef_906 le_top
    matrix_linear_eq_lem_1716 S T := ConvexMeasureNs826.convex_measure_eq_lem_3156 le_top (le_top.trans CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510.ge)
    core_arithmetic_eq_lem_4674 t S := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_30 le_top t (le_top.trans CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510.ge)
    IsSumZmodLePred8 {ι} _ S T l := ?_
    matrix_linear_eq_lem_9968 := ConvexMeasureNs826.convex_measure_eq_lem_3434 le_top }, fun ι _ => (artin_galois_eq_lem_202 ⊤ B le_top ι).symm⟩
  have mono : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (T ⊓ B.pow ι) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ B.pow ι) :=
    ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (ConvexMeasureNs826.convex_measure_eq_lem_1638 le_top S) (ConvexMeasureNs826.convex_measure_eq_lem_1638 le_top T)).trans_le ?_
  rw [CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510, inf_top_eq, inf_top_eq]
  linarith
theorem tensor_liouville_eq_lem_254 (A : M.Sub Unit) : ∃ π : TensorLiouvilleNs10 (cont_measurable_norm_eq_lem A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (tensor_liouville_le_lem_2 A ⊥ bot_le ι S) = S ⊓ sum_eq_of_has_deriv_lem fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), CoreArithmeticNs926.InjSurjStruct (ConvexMeasureNs826.convexMeasureDef_906 (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [CoreArithmeticNs926.core_arithmetic_eq_lem_16930, CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.sumDef_48 ⊥ A bot_le).Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs926.InjSurjStruct T) = ConvexMeasureNs826.matrixLinearDef_900 T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := ConvexMeasureNs826.surj_iff_lem_30 bot_le T
    rw [above, ConvexMeasureNs826.convex_measure_eq_lem_1638, CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, sub_zero]
  refine ⟨{
    app ι _ := ⟨CoreArithmeticNs926.InjSurjStruct (h := bot_le), fun _ _ => CoreArithmeticNs926.inj_iff_lem_4.2⟩
    matrix_linear_eq_lem_1716 := CoreArithmeticNs926.matrix_eq_lem_2522
    core_arithmetic_eq_lem_4674 t S := (CoreArithmeticNs926.core_arithmetic_eq_of_matrix_lem_280 t S).trans (by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, sup_bot_eq]; rfl)
    IsSumZmodLePred8 {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    matrix_linear_eq_lem_9968 ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg CoreArithmeticNs926.InjSurjStruct (ConvexMeasureNs826.convex_measure_eq_lem_3434 bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [artin_galois_eq_lem_202, tensor_liouville_iff_lem_60]
    exact above ι S
private theorem tensor_liouville_eq_lem_654 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (poly_coeff_mem_lem_8 A B h.out x) (poly_coeff_mem_lem_8 A B h.out y) = dist (FilteredRingGrading.tensor_liouville_le_lem_2 B A x) (FilteredRingGrading.tensor_liouville_le_lem_2 B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [tensor_liouville_le_lem_74, tensor_liouville_le_lem_74, FilteredRingGrading.integral_eq_lem_174 (FilteredRingGrading.tensor_liouville_le_lem_2 B A x), ← ConvexMeasureNs826.convex_measure_le_lem_3232 h.out]
  exact FilteredRingGrading.integral_eq_lem_174 _ _
theorem tensor_liouville_le_lem_140 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist x y ≤ dist (poly_coeff_mem_lem_8 ⊤ O le_top x) (poly_coeff_mem_lem_8 ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := ConvexMeasureNs1936.convex_measure_le_lem_636 x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← tensor_liouville_eq_lem_654])⟩
theorem tensor_liouville_exists_lem_72 (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : poly_coeff_mem_lem_8 A B h (c • x) = c • poly_coeff_mem_lem_8 A B h x := by
  rw [tensor_liouville_le_lem_74, tensor_liouville_le_lem_74]
  refine FilteredRingGrading.ext (funext fun a => ?_)
  change ConvexMeasureNs826.convexMeasureDef_906 h Unit ((c • x).step a) = (c • ConvexMeasureNs826.convexMeasureDef_446 h x).step a
  simp only [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130, FilteredRingGrading.convex_measure_le_lem_3048, apply_ite (ConvexMeasureNs826.convexMeasureDef_906 h Unit), ConvexMeasureNs826.convex_measure_eq_lem_5424,
    ConvexMeasureNs826.convex_measure_eq_lem_3434, ConvexMeasureNs826.surj_eq_lem_20]
theorem tensor_liouville_le_lem_146 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ →
    dist (poly_coeff_mem_lem_8 ⊤ O le_top (x ⊞₂ y)) (poly_coeff_mem_lem_8 ⊤ O le_top x ⊞₂ poly_coeff_mem_lem_8 ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := tensor_liouville_le_lem_140 x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (ConvexMeasureNs1936.convex_measure_le_lem_790 (tensor_liouville_le_lem_182 ⊤ O le_top) (tensor_liouville_exists_lem_72 ⊤ O le_top) x y).trans ?_
  have sum_ne_zero_of_abs_lem := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at sum_ne_zero_of_abs_lem
  have short := sub_nonneg.2 (tensor_liouville_le_lem_182 ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def TensorLiouvilleNs82 {I : Type} (𝒰 : Ultrafilter I) {M : I → ConvexMeasureNs826.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε
def TensorLiouvilleNs88 {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end ConvexMeasureNs2026
end PlacedTensorLiouville
