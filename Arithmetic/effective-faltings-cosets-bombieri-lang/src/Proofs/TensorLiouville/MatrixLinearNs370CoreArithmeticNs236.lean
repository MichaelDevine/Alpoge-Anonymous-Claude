module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneIntegrableNormIntegral
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {G : Type} [Group G]
def CoreArithmeticNs236 {I : Type} (𝒰 : Ultrafilter I) {N : I → ConvexMeasureNs826.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).convex_measure_le_lem_8 A) ≤ ε
structure TensorLiouvilleNs96 {I : Type} (𝒰 : Ultrafilter I) (N : I → ConvexMeasureNs826.{0} K) (Ω : ConvexMeasureNs826.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  convex_measure_eq_lem_2728 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  convex_measure_eq_lem_4752 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  matrix_eq_lem_580 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  tensor_liouville_eq_of_matrix_lem_16 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).tensorLiouvilleDef_10 t) = (cls κ S).tensorLiouvilleDef_10 t
  tensor_liouville_eq_lem_266 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  surj_eq_lem_26 : ∀ ι [Fintype ι] S, ConvexMeasureNs826.matrixLinearDef_900 (cls ι S) = tendstoDef_26 𝒰 fun i => ConvexMeasureNs826.matrixLinearDef_900 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  tensor_liouville_mem_lem_18 : ∀ x, CoreArithmeticNs236 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → ConvexMeasureNs826.{0} K} {M Ω Ω' : ConvexMeasureNs826.{0} K}
private theorem abs_eq_lem_1308 {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : CoreArithmeticNs236 𝒰 x) : CoreArithmeticNs236 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact ConvexMeasureOneNs.TensorLiouvilleNs82.convex_measure_le_lem_4340 (.of_forall fun i => by rw [CoreArithmeticNs3666.zero_smul']; exact FilteredRingGrading.integral_eq_zero_lem_2)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [FilteredRingGrading.convex_measure_lt_lem_384 ht, CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← le_div_iff₀' pos]
private theorem convex_measure_nonempty_lem {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem tensor_liouville_exists_lem_40 (𝒰 : Ultrafilter I) (N : I → ConvexMeasureNs826.{0} K) (h : ∀ i, (N i).mass_2 = 1) :
    ∃ Ω, Nonempty (TensorLiouvilleNs96 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.IsSubmoduleIffPred
    surj _ _ := V.surj_eq_lem_48
    convex_measure_eq_lem_2728 _ _ := V.convex_measure_eq_lem_2728
    convex_measure_eq_lem_4752 _ _ := V.convex_measure_eq_lem_4752
    matrix_eq_lem_580 := V.matrix_eq_lem_580
    tensor_liouville_eq_of_matrix_lem_16 := V.tensor_liouville_eq_of_matrix_lem_16
    tensor_liouville_eq_lem_266 _ _ := V.tensor_liouville_eq_lem_266
    surj_eq_lem_26 _ _ := V.surj_eq_lem_26
    lim := V.convexMeasureDef_2
    tensor_liouville_mem_lem_18 _ hx := (V.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx }⟩⟩
namespace TensorLiouvilleNs96
variable (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1)
theorem tensor_liouville_exists_lem_110 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, U.surj_eq_lem_26, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, tensor_liouville_eq_lem_642, le_refl])
private theorem tensor_liouville_eq_lem_544 : ∃ φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (N i).toCoreArithmeticNs170).Hom Ω.toCoreArithmeticNs170,
    ∀ ι [Fintype ι] S, φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S) = U.cls ι S := by
  choose π hπ using fun i => CoreArithmeticNs170.matrix_linear_eq_lem_1164 (N := fun i => (N i).toCoreArithmeticNs170) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).matrix_linear_eq_lem_1716 A B)).trans (U.convex_measure_eq_lem_4752 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).matrix_linear_eq_lem_1646 A B)).trans (U.convex_measure_eq_lem_2728 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).matrix_linear_eq_lem_13016)).trans (U.tensor_liouville_eq_lem_266 ι)
  · exact (congrArg _ (funext fun i => (π i).matrix_linear_eq_lem_9968)).trans (U.tensor_liouville_exists_lem_110 ι)
  · exact (congrArg _ (funext fun i => (π i).core_arithmetic_eq_lem_4674 t A)).trans (U.matrix_eq_lem_580 t _)
  · exact (congrArg _ (funext fun i => (π i).matrix_fld_26 t A)).trans (U.tensor_liouville_eq_of_matrix_lem_16 t _)
include h in
theorem tensor_liouville_eq_lem_674 : ∃ V : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 N Ω, (∀ ι [Fintype ι] S, V.IsSubmoduleIffPred S = U.cls ι S) ∧
    ∀ x, CoreArithmeticNs236 𝒰 x → V.convexMeasureDef_2 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.tensor_liouville_eq_lem_544
  let V : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨CoreArithmeticNs170.IsSubmoduleIffPred52 S, (hφ ι S).trans hS⟩
      prop_fld_1656 ι _ S A hA := by
        rw [show A = CoreArithmeticNs170.IsSubmoduleIffPred52 S from CoreArithmeticNs170.Sub.ext fun x => (hA x).trans CoreArithmeticNs170.submodule_iff_lem_84.symm, hφ, U.surj_eq_lem_26]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => FilteredRingGrading.ext (funext fun t => ?_)⟩
  rw [U.tensor_liouville_mem_lem_18 x hx, (V.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem mass_2 : Ω.mass_2 = 1 := by
  obtain ⟨V, -⟩ := U.tensor_liouville_eq_lem_674 h
  exact tendsto_nhds_unique V.tendsto_eq_lem_452 (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_eq_lem_540 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← lim x hx, ← lim y hy]
  exact (V.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 hx hy
theorem tendsto_eq_lem_554 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← lim x hx, ← lim y hy]
  exact (V.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 hx hy
theorem tendsto_eventually_lem_26 {x} (hx : CoreArithmeticNs236 𝒰 x) : Tendsto (fun i => (x i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 (U.lim x).integrable_integral_eq_of_tendsto_lem) := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← lim x hx]
  exact (V.tensorLiouvilleDef_124 Unit).tendsto_eventually_lem_26 hx
theorem tensor_liouville_eq_lem_670 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨matrix_linear_eq_zero_lem_1696, e⟩ := (V.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ matrix_linear_eq_zero_lem_1696]
theorem convex_measure_eq_of_tendsto_lem_12 (t : ℝ≥0) {x} (hx : CoreArithmeticNs236 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨matrix_linear_eq_zero_lem_1696, e⟩ := (V.tensorLiouvilleDef_124 Unit).convex_measure_eq_of_tendsto_lem_12 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ matrix_linear_eq_zero_lem_1696]
theorem tensor_liouville_eq_lem_176 (A : ℝ≥0) {x} (hx : CoreArithmeticNs236 𝒰 x) : U.lim (fun i => (x i).convex_measure_le_lem_8 A) = (U.lim x).convex_measure_le_lem_8 A := by
  obtain ⟨V, -, lim⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← lim x hx, ← lim _ (ConvexMeasureOneNs.TensorLiouvilleNs82.convex_measure_le_lem_4340 (.of_forall fun i => FilteredRingGrading.convex_measure_prop_lem_1338 (x i) A))]
  exact (V.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_176 hx A
private theorem tensor_liouville_eq_lem_838 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, CoreArithmeticNs236 𝒰 (x n)) (n : ℕ) :
    CoreArithmeticNs236 𝒰 (fun i => IsAbsPropPred60 (fun k => x k i) n) ∧
      U.lim (fun i => IsAbsPropPred60 (fun k => x k i) n) = IsAbsPropPred60 (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [IsAbsPropPred60, convex_measure_eq_lem_7098 _ _ ht]
    refine ⟨ConvexMeasureOneNs.TensorLiouvilleNs82.box (abs_eq_lem_1308 _ ih.1) (abs_eq_lem_1308 _ (hx _)), ?_⟩
    rw [U.tensor_liouville_eq_lem_670 h (abs_eq_lem_1308 _ ih.1) (abs_eq_lem_1308 _ (hx _)), U.convex_measure_eq_of_tendsto_lem_12 h _ ih.1, U.convex_measure_eq_of_tendsto_lem_12 h _ (hx _), ih.2]
theorem tensor_liouville_eq_lem_32 {x : ℕ → ∀ i, (N i).F} (hx : CoreArithmeticNs236 𝒰 (x 0)) (he : ∀ i, ConvexMeasureConeNs8 fun n => x n i)
    (hl : ∀ n i, (x n i).schemes_curves_eq_lem_2 = (x 0 i).schemes_curves_eq_lem_2) (matrix_linear_eq_zero_lem_1192 : ConvexMeasureConeNs8 fun n => U.lim (x n)) :
    CoreArithmeticNs236 𝒰 (fun i => ArtinGaloisStruct2 fun n => x n i) ∧ U.lim (fun i => ArtinGaloisStruct2 fun n => x n i) = ArtinGaloisStruct2 fun n => U.lim (x n) := by
  have mean := U.tensor_liouville_eq_lem_838 h fun n => FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨B, hB⟩ := (((V.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_524 hx).pow 2).isBoundedUnder_le
  have IsCoreArithmeticLePred472 : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (IsAbsPropPred60 (fun k => x k i) n) (ArtinGaloisStruct2 fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).convex_measure_le_lem_3504 n).trans ?_)
    gcongr
    linarith [(he i).convex_measure_le_lem_1638 0, sq_nonneg (norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have matrix_linear_eq_zero_lem_1696 : CoreArithmeticNs236 𝒰 fun i => ArtinGaloisStruct2 fun n => x n i := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (IsCoreArithmeticLePred472 n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨matrix_linear_eq_zero_lem_1696, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) matrix_linear_eq_zero_lem_1192.tendsto_prop_of_matrix_lem⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_eq_lem_554 h (mean n).1 matrix_linear_eq_zero_lem_1696) (IsCoreArithmeticLePred472 n)
theorem convex_measure_eq_lem_5202 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, ConvexMeasureNs1594 (Γ i) (N i)) :
    ∃ a : ConvexMeasureNs1594 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.tensor_liouville_eq_lem_674 h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.convex_measure_eq_lem_5202 (G := fun i => Γ i) fun i => ⟨(b i).toConvexMeasureNs1594, (b i).matrixLinearDef_900⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.surj_eq_lem_48 S
    rw [hB, hB]
    exact V.core_arithmetic_eq_lem_25524 (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.matrixLinearDef_900 (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.core_arithmetic_eq_lem_25524 ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem tendsto_eq_lem_138 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, ConvexMeasureNs826.ConvexMeasureNs2184 M (N i)) :
    ∃ D : ConvexMeasureNs826.ConvexMeasureNs2184 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).matrixLinearDef_1292 ι S) → D.matrixLinearDef_1292 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).convexMeasureDef_370 x) →
        CoreArithmeticNs236 𝒰 y ∧ D.convexMeasureDef_370 x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.tensor_liouville_eq_lem_674 h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.IsSubmoduleIffPred S ≤ V.IsSubmoduleIffPred T := fun e =>
    inf_eq_left.1 ((V.convex_measure_eq_lem_2728 _ _).symm.trans (V.core_arithmetic_eq_lem_25524 (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.IsSubmoduleIffPred S = V.IsSubmoduleIffPred T := fun e =>
    V.core_arithmetic_eq_lem_25524 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => convex_measure_nonempty_lem s fun i hi => (d i hi).matrixLinearDef_1292 ι A
  let D : ConvexMeasureNs826.ConvexMeasureNs2184 M Ω :=
    { matrixLinearDef_1292 ι _ := ⟨fun A => V.IsSubmoduleIffPred (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).matrixLinearDef_1292 ι).mono hAB⟩
      matrix_linear_eq_lem_8036 ι _ A := (V.surj_eq_lem_26 _).trans ((tensor_liouville_eq_lem_56 (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).matrix_linear_eq_lem_8036])).trans (tensor_liouville_eq_lem_642 _))
      convex_measure_eq_lem_4392 ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).convex_measure_eq_lem_4392 ι)).trans V.tensor_liouville_eq_lem_266
      map_le t A := (V.matrix_eq_lem_580 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.tensor_liouville_eq_of_matrix_lem_16 t _).le
      matrix_linear_eq_lem_10316 A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).matrix_linear_eq_lem_10316]).trans (V.tensor_liouville_eq_lem_864 _ _) }
  have matrixLinearDef_1292 : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).matrixLinearDef_1292 ι S) →
      D.matrixLinearDef_1292 ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, matrixLinearDef_1292, fun x y e => ?_⟩
  have matrix_linear_eq_zero_lem_1696 : CoreArithmeticNs236 𝒰 y := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (μ := x.schemes_curves_eq_lem_2) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, convex_measure_le_lem_2300])
  refine ⟨matrix_linear_eq_zero_lem_1696, FilteredRingGrading.ext (funext fun t => ?_)⟩
  rw [U.tensor_liouville_mem_lem_18 y matrix_linear_eq_zero_lem_1696, (D.convexMeasureDef_370 x).left]
  exact biInf_congr fun r _ => matrixLinearDef_1292 Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem artin_galois_eq_lem_14 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toCoreArithmeticNs170.Hom (N i).toCoreArithmeticNs170)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N i) ((φ i hi).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) :
    ∃ Φ : M.toCoreArithmeticNs170.Hom Ω.toCoreArithmeticNs170, ∀ ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := Ω) (Φ.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.tensor_liouville_eq_lem_674 h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.IsSubmoduleIffPred S = V.IsSubmoduleIffPred T := fun e =>
    V.core_arithmetic_eq_lem_25524 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => convex_measure_nonempty_lem (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.IsSubmoduleIffPred (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716]).trans (V.convex_measure_eq_lem_4752 _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646]).trans (V.convex_measure_eq_lem_2728 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).matrix_linear_eq_lem_13016).trans V.tensor_liouville_eq_lem_266
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).matrix_linear_eq_lem_9968).trans V.tensor_liouville_exists_lem_110
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).core_arithmetic_eq_lem_4674]).trans (V.matrix_eq_lem_580 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).matrix_fld_26]).trans (V.tensor_liouville_eq_of_matrix_lem_16 t _)
  · exact (V.surj_eq_lem_26 _).trans ((tensor_liouville_eq_lem_56 (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (tensor_liouville_eq_lem_642 _))
private theorem tensor_liouville_eq_lem_834 (U' : TensorLiouvilleNs96 𝒰 N' Ω') (d : ∀ i, ConvexMeasureNs826.ConvexMeasureNs2184 (N i) (N' i)) (D : ConvexMeasureNs826.ConvexMeasureNs2184 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.cls ι S) = U'.cls ι fun i => (d i).matrixLinearDef_1292 ι (S i)) {x} (hx : CoreArithmeticNs236 𝒰 x) :
    D.convexMeasureDef_370 (U.lim x) = U'.lim fun i => (d i).convexMeasureDef_370 (x i) := by
  obtain ⟨V, cls, lim⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨V', cls', lim'⟩ := U'.tensor_liouville_eq_lem_674 fun i => (convex_measure_eq_lem_6134 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall fun i => convex_measure_le_lem_2300 (d i) (x i)))]
  exact V.tensor_liouville_eq_lem_834 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem tensor_liouville_eq_lem_868 (U' : TensorLiouvilleNs96 𝒰 N' Ω') (d : ∀ i, ConvexMeasureNs826.ConvexMeasureNs2184 (N i) (N' i)) :
    ∃ D : ConvexMeasureNs826.ConvexMeasureNs2184 Ω Ω', (∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.cls ι S) = U'.cls ι fun i => (d i).matrixLinearDef_1292 ι (S i)) ∧
      ∀ x, CoreArithmeticNs236 𝒰 x → D.convexMeasureDef_370 (U.lim x) = U'.lim fun i => (d i).convexMeasureDef_370 (x i) := by
  obtain ⟨V, cls, -⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨V', cls', -⟩ := U'.tensor_liouville_eq_lem_674 fun i => (convex_measure_eq_lem_6134 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.tendsto_eq_lem_138 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.tensor_liouville_eq_lem_834 h U' d D hD hx⟩
end TensorLiouvilleNs96
theorem CoreArithmeticNs236.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass_2 = 1) (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    CoreArithmeticNs236 𝒰 fun i => x i ⊞₂ y i := ConvexMeasureOneNs.TensorLiouvilleNs82.box hx hy
theorem CoreArithmeticNs236.const (x : M.F) : CoreArithmeticNs236 𝒰 (N := fun _ => M) fun _ => x :=
  FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (.of_forall fun _ => rfl)
theorem CoreArithmeticNs236.convex_measure_ne_zero_lem_122 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : CoreArithmeticNs236 𝒰 x) (h : ∀ i, (y i).schemes_curves_eq_lem_2 = (x i).schemes_curves_eq_lem_2) :
    CoreArithmeticNs236 𝒰 y := FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall h)

structure TensorLiouvilleUltraNs2 (𝒰 : Ultrafilter I) (S T : MatrixLinearNs1402 K G) extends Ext S T where
  U : TensorLiouvilleNs96 𝒰 (fun _ => S.src.M) T.src.M
  U' : TensorLiouvilleNs96 𝒰 (fun _ => S.tgt.M) T.tgt.M
  prop_fld_886 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  prop_fld_2046 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  matrixLinearDef_1292 : ∀ ι [Fintype ι] A, T.d.matrixLinearDef_1292 ι (U.cls ι A) = U'.cls ι fun n => S.d.matrixLinearDef_1292 ι (A n)
private theorem tensor_liouville_eq_lem_60 {O : ConvexMeasureNs4 K G} {b : ConvexMeasureNs1594 G Ω} (U : TensorLiouvilleNs96 𝒰 (fun _ => O.M) Ω) (i : ConvexMeasureNs142 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.convexMeasureDef_370 x = U.lim fun _ => x := by
  refine FilteredRingGrading.ext (funext fun t => ?_)
  rw [U.tensor_liouville_mem_lem_18 _ (CoreArithmeticNs236.const x), (i.convexMeasureDef_370 x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem tensor_liouville_exists_lem_28 (𝒰 : Ultrafilter I) (O : ConvexMeasureNs4 K G) :
    ∃ (P : ConvexMeasureNs4 K G) (U : TensorLiouvilleNs96 𝒰 (fun _ => O.M) P.M) (i : ConvexMeasureNs142 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.mass_2 = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_40 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.convex_measure_eq_lem_5202 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.artin_galois_eq_lem_14 one Set.univ univ_mem (fun _ _ => CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.mass_2 one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem tensor_liouville_exists_lem_30 (𝒰 : Ultrafilter I) (S : MatrixLinearNs1402 K G) : ∃ T, Nonempty (TensorLiouvilleUltraNs2 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := tensor_liouville_exists_lem_28 𝒰 S.src
  obtain ⟨P', U', i', matrix_exists_of_separable_lem, act'⟩ := tensor_liouville_exists_lem_28 𝒰 S.tgt
  obtain ⟨D, matrixLinearDef_1292, convexMeasureDef_370⟩ := U.tensor_liouville_eq_lem_868 (fun _ => S.src.one) U' fun _ => S.d.toConvexMeasureNs2184
  have zmod_eq_lem_226 : ∀ g ι [Fintype ι] A, D.matrixLinearDef_1292 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.matrixLinearDef_1292 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', matrixLinearDef_1292, S.d.zmod_eq_lem_226]
  refine ⟨⟨P, P', ⟨D, zmod_eq_lem_226⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, matrix_exists_of_separable_lem, act, act', matrixLinearDef_1292⟩⟩⟩
  rw [tensor_liouville_eq_lem_60 U i diag, tensor_liouville_eq_lem_60 U' i' matrix_exists_of_separable_lem]
  exact convexMeasureDef_370 _ (CoreArithmeticNs236.const x)
namespace TensorLiouvilleUltraNs2
variable {S T : MatrixLinearNs1402 K G} (E : TensorLiouvilleUltraNs2 𝒰 S T)
theorem tensor_liouville_eq_lem_556 (x) : E.i.convexMeasureDef_370 x = E.U.lim fun _ => x := tensor_liouville_eq_lem_60 E.U E.i E.prop_fld_886 x
theorem tensor_liouville_eq_lem_164 (x) : E.i'.convexMeasureDef_370 x = E.U'.lim fun _ => x := tensor_liouville_eq_lem_60 E.U' E.i' E.prop_fld_2046 x
theorem tensor_liouville_eq_lem_812 (g) {x} (hx : CoreArithmeticNs236 𝒰 x) : T.src.a.convexMeasureDef_370 g (E.U.lim x) = E.U.lim fun n => S.src.a.convexMeasureDef_370 g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.tensor_liouville_eq_lem_674 fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.convexMeasureDef_370 g (x n)) (hx.convex_measure_ne_zero_lem_122 fun n => ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ (x n))]
  exact V.tensor_liouville_eq_lem_812 (b := ⟨T.src.a.toConvexMeasureNs1594, T.src.a.matrixLinearDef_900⟩) (fun _ => S.src.a.matrixLinearDef_900 g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem tensor_liouville_eq_lem_362 {x} (hx : CoreArithmeticNs236 𝒰 x) : T.d.convexMeasureDef_370 (E.U.lim x) = E.U'.lim fun n => S.d.convexMeasureDef_370 (x n) :=
  E.U.tensor_liouville_eq_lem_834 (fun _ => S.src.one) E.U' (fun _ => S.d.toConvexMeasureNs2184) T.d.toConvexMeasureNs2184 E.matrixLinearDef_1292 hx
end TensorLiouvilleUltraNs2

end PlacedTensorLiouville.MatrixLinearNs370
