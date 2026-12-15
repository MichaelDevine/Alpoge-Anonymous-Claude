module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart4
public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14Part2
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneIntegrableNormIntegralPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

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
  matrix_eq_lem_580 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  tensor_liouville_eq_of_matrix_lem_16 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).tensorLiouvilleDef_10 t) = (cls κ S).tensorLiouvilleDef_10 t
  tensor_liouville_eq_lem_266 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  surj_eq_lem_26 : ∀ ι [Fintype ι] S, ConvexMeasureNs826.matrixLinearDef_900 (cls ι S) = tendstoDef_26 𝒰 fun i => ConvexMeasureNs826.matrixLinearDef_900 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  tensor_liouville_mem_lem_18 : ∀ x, CoreArithmeticNs236 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → ConvexMeasureNs826.{0} K} {M Ω Ω' : ConvexMeasureNs826.{0} K}
private theorem convex_measure_nonempty_lem {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem tensor_liouville_exists_lem_40 (𝒰 : Ultrafilter I) (N : I → ConvexMeasureNs826.{0} K) (h : ∀ i, (N i).mass_2 = 1) :
    ∃ Ω, Nonempty (TensorLiouvilleNs96 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.IsSubmoduleIffPred, fun ι _ => V.surj_eq_lem_48, fun ι _ => V.convex_measure_eq_lem_2728,
    fun ι _ => V.convex_measure_eq_lem_4752, V.matrix_eq_lem_580, V.tensor_liouville_eq_of_matrix_lem_16, fun ι _ => V.tensor_liouville_eq_lem_266, fun ι _ => V.surj_eq_lem_26, V.convexMeasureDef_2,
    fun _ hx => (V.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx⟩⟩⟩
namespace TensorLiouvilleNs96
variable (U : TensorLiouvilleNs96 𝒰 N Ω) (h : ∀ i, (N i).mass_2 = 1)
theorem tensor_liouville_exists_lem_110 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.matrix_eq_lem_580 (0 : Matrix ι ι K) fun _ => ⊤
private theorem tensor_liouville_eq_lem_544 : ∃ φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (N i).toCoreArithmeticNs170).Hom Ω.toCoreArithmeticNs170,
    ∀ ι [Fintype ι] S, φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (CoreArithmeticNs170.matrixLinearDef_948 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (CoreArithmeticNs170.matrix_linear_eq_lem_2384 S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    try obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
  · simp only [← CoreArithmeticNs170.matrix_linear_eq_lem_7894, CoreArithmeticNs170.matrix_linear_eq_lem_2384]; exact U.convex_measure_eq_lem_4752 ι S T
  · simp only [← CoreArithmeticNs170.matrix_linear_eq_lem_8580, CoreArithmeticNs170.matrix_linear_eq_lem_2384]; exact U.convex_measure_eq_lem_2728 ι S T
  · simp only [← CoreArithmeticNs170.matrix_linear_eq_lem_4438, CoreArithmeticNs170.matrix_linear_eq_lem_2384]; exact U.tensor_liouville_eq_lem_266 ι
  · simp only [← CoreArithmeticNs170.matrix_eq_lem_1068, CoreArithmeticNs170.matrix_linear_eq_lem_2384]; exact U.tensor_liouville_exists_lem_110 ι
  · show U.cls _ (CoreArithmeticNs170.matrixLinearDef_948 _) = (U.cls _ (CoreArithmeticNs170.matrixLinearDef_948 _)).map t
    simpa only [← CoreArithmeticNs170.matrix_eq_lem_1476, CoreArithmeticNs170.matrix_linear_eq_lem_2384] using U.matrix_eq_lem_580 t S
  · show U.cls _ (CoreArithmeticNs170.matrixLinearDef_948 _) = (U.cls _ (CoreArithmeticNs170.matrixLinearDef_948 _)).tensorLiouvilleDef_10 t
    simpa only [← CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1148, CoreArithmeticNs170.matrix_linear_eq_lem_2384] using U.tensor_liouville_eq_of_matrix_lem_16 t S
include h in
theorem tensor_liouville_eq_lem_674 : ∃ V : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 N Ω, (∀ ι [Fintype ι] S, V.IsSubmoduleIffPred S = U.cls ι S) ∧
    ∀ x, CoreArithmeticNs236 𝒰 x → V.convexMeasureDef_2 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.tensor_liouville_eq_lem_544
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = CoreArithmeticNs170.IsSubmoduleIffPred52 S := CoreArithmeticNs170.Sub.ext fun x => (hA x).trans CoreArithmeticNs170.submodule_iff_lem_84.symm
    rw [hφ]; exact U.surj_eq_lem_26 ι S
  · refine FilteredRingGrading.ext (funext fun t => ?_)
    rw [CoreArithmeticExtendNs4.TensorLiouvilleNs12.tensor_liouville_mem_lem_18 _ hx, U.tensor_liouville_mem_lem_18 x hx]
    simp only [ConvexMeasureNs826.TensorLiouvilleNs12.mono_eq_lem_128, ConvexMeasureNs826.TensorLiouvilleNs12.IsSubmoduleIffPred, hφ]
include U h
theorem mass_2 : Ω.mass_2 = 1 :=
  let ⟨V, _⟩ := U.tensor_liouville_eq_lem_674 h
  tendsto_nhds_unique V.tendsto_eq_lem_452 (by simp only [h]; exact tendsto_const_nhds)
theorem tendsto_eq_lem_540 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← hV x hx, ← hV y hy]; exact CoreArithmeticExtendNs4.TensorLiouvilleNs12.tendsto_eq_lem_540 _ hx hy
theorem tendsto_eq_lem_554 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← hV x hx, ← hV y hy]; exact CoreArithmeticExtendNs4.TensorLiouvilleNs12.tendsto_eq_lem_554 _ hx hy
theorem tendsto_eventually_lem_26 {x} (hx : CoreArithmeticNs236 𝒰 x) : Tendsto (fun i => (x i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 (U.lim x).integrable_integral_eq_of_tendsto_lem) := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  rw [← hV x hx]; exact CoreArithmeticExtendNs4.TensorLiouvilleNs12.tendsto_eventually_lem_26 _ hx
theorem tensor_liouville_eq_lem_670 {x y} (hx : CoreArithmeticNs236 𝒰 x) (hy : CoreArithmeticNs236 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨hb, e⟩ := (V.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem convex_measure_eq_of_tendsto_lem_12 (t : ℝ≥0) {x} (hx : CoreArithmeticNs236 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨hs, e⟩ := (V.tensorLiouvilleDef_124 Unit).convex_measure_eq_of_tendsto_lem_12 hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem tensor_liouville_eq_lem_176 (A : ℝ≥0) {x} (hx : CoreArithmeticNs236 𝒰 x) :
    U.lim (fun i => (x i).convex_measure_le_lem_8 A) = (U.lim x).convex_measure_le_lem_8 A := by
  obtain ⟨V, -, hV⟩ := U.tensor_liouville_eq_lem_674 h
  have hc : CoreArithmeticNs236 𝒰 fun i => (x i).convex_measure_le_lem_8 A :=
    ConvexMeasureOneNs.TensorLiouvilleNs82.convex_measure_le_lem_4340 (.of_forall fun i => FilteredRingGrading.convex_measure_prop_lem_1338 _ A)
  rw [← hV x hx, ← hV _ hc]; exact CoreArithmeticExtendNs4.TensorLiouvilleNs12.tensor_liouville_eq_lem_176 _ hx A
private theorem tensor_liouville_eq_lem_838 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, CoreArithmeticNs236 𝒰 (x n)) (n : ℕ) :
    CoreArithmeticNs236 𝒰 (fun i => IsAbsPropPred60 (fun k => x k i) n) ∧
      U.lim (fun i => IsAbsPropPred60 (fun k => x k i) n) = IsAbsPropPred60 (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.tensor_liouville_eq_lem_674 h
  have core_arithmetic_eq_lem_17954 (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : CoreArithmeticNs236 𝒰 y) : CoreArithmeticNs236 𝒰 fun i => c • y i :=
    ((V.tensorLiouvilleDef_124 Unit).convex_measure_eq_of_tendsto_lem_12 hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [IsAbsPropPred60, convex_measure_eq_lem_7098 _ _ ht]
    have ha := core_arithmetic_eq_lem_17954 (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := core_arithmetic_eq_lem_17954 (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 ha hb).1, ?_⟩
    rw [U.tensor_liouville_eq_lem_670 h ha hb, U.convex_measure_eq_of_tendsto_lem_12 h _ ih.1, U.convex_measure_eq_of_tendsto_lem_12 h _ (hx _), ih.2]
theorem tensor_liouville_eq_lem_32 {x : ℕ → ∀ i, (N i).F} (hx : CoreArithmeticNs236 𝒰 (x 0)) (he : ∀ i, ConvexMeasureConeNs8 fun n => x n i)
    (hl : ∀ n i, (x n i).schemes_curves_eq_lem_2 = (x 0 i).schemes_curves_eq_lem_2) (matrix_linear_eq_zero_lem_1192 : ConvexMeasureConeNs8 fun n => U.lim (x n)) :
    CoreArithmeticNs236 𝒰 (fun i => ArtinGaloisStruct2 fun n => x n i) ∧
      U.lim (fun i => ArtinGaloisStruct2 fun n => x n i) = ArtinGaloisStruct2 fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.tensor_liouville_eq_lem_674 h
  have hxn n : CoreArithmeticNs236 𝒰 (x n) := FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm_integral_eq_of_measurable_lem (x 0 i) ^ 2 < B :=
    ⟨_, (((V.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_524 hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have sum_ne_zero_of_abs_lem n : ∀ᶠ i in (𝒰 : Filter I),
      dist (ArtinGaloisStruct2 fun k => x k i) (IsAbsPropPred60 (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).convex_measure_le_lem_3504 n).trans ?_))
    gcongr
    exact (((he i).convex_measure_le_lem_1638 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : CoreArithmeticNs236 𝒰 fun i => ArtinGaloisStruct2 fun k => x k i := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.tensor_liouville_eq_lem_838 h hxn n).1, (sum_ne_zero_of_abs_lem n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) matrix_linear_eq_zero_lem_1192.tendsto_prop_of_matrix_lem⟩
  rw [← (U.tensor_liouville_eq_lem_838 h hxn n).2, dist_comm]
  exact le_of_tendsto (U.tendsto_eq_lem_554 h hT (U.tensor_liouville_eq_lem_838 h hxn n).1) (sum_ne_zero_of_abs_lem n)
theorem convex_measure_eq_lem_5202 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, ConvexMeasureNs1594 (Γ i) (N i)) :
    ∃ a : ConvexMeasureNs1594 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨B, hB⟩ := V.convex_measure_eq_lem_5202 fun i => (⟨(b i).toConvexMeasureNs1594, (b i).matrixLinearDef_900⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.matrixLinearDef_900 (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.surj_eq_lem_48 A
    simp only [hB]
    exact V.core_arithmetic_eq_lem_25524 (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.IsSubmoduleIffPred T = (B.hom (π g)).app ι (V.IsSubmoduleIffPred S); rw [hB]
    exact V.core_arithmetic_eq_lem_25524 ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem tendsto_eq_lem_138 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, ConvexMeasureNs826.ConvexMeasureNs2184 M (N i)) :
    ∃ D : ConvexMeasureNs826.ConvexMeasureNs2184 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).matrixLinearDef_1292 ι S) → D.matrixLinearDef_1292 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).convexMeasureDef_370 x) →
        CoreArithmeticNs236 𝒰 y ∧ D.convexMeasureDef_370 x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.tensor_liouville_eq_lem_674 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    convex_measure_nonempty_lem s fun i hi => (d i hi).matrixLinearDef_1292 ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.IsSubmoduleIffPred X = V.IsSubmoduleIffPred Y := fun e => V.core_arithmetic_eq_lem_25524 (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.IsSubmoduleIffPred X ≤ V.IsSubmoduleIffPred Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.mono_eventually_lem_4 inf_le_right)
  let D : ConvexMeasureNs826.ConvexMeasureNs2184 M Ω := ⟨fun ι _ => ⟨fun A => V.IsSubmoduleIffPred (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).matrixLinearDef_1292 ι).mono e⟩,
    fun ι _ A => by
      show ConvexMeasureNs826.matrixLinearDef_900 (V.IsSubmoduleIffPred _) = _
      rw [V.surj_eq_lem_26, tensor_liouville_eq_lem_56 (g := fun _ => ConvexMeasureNs826.matrixLinearDef_900 A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg ConvexMeasureNs826.matrixLinearDef_900 (hF _ _ _ _ hi)).trans ((d i hi).matrix_linear_eq_lem_8036 ι A) :)), tensor_liouville_eq_lem_642],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).convex_measure_eq_lem_4392 ι).trans V.tensor_liouville_eq_lem_266,
    fun t A => by
      show (V.IsSubmoduleIffPred _).map t ≤ V.IsSubmoduleIffPred _
      rw [← V.matrix_eq_lem_580]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.IsSubmoduleIffPred _ ≤ (V.IsSubmoduleIffPred _).tensorLiouvilleDef_10 t
      rw [← V.tensor_liouville_eq_of_matrix_lem_16]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.IsSubmoduleIffPred _ = (V.IsSubmoduleIffPred _).convex_measure_eq_lem_4092 (V.IsSubmoduleIffPred _)
      rw [← V.tensor_liouville_eq_lem_864]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).matrix_linear_eq_lem_10316]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : CoreArithmeticNs236 𝒰 y := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (μ := x.schemes_curves_eq_lem_2)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ convex_measure_le_lem_2300 _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [CoreArithmeticExtendNs4.TensorLiouvilleNs12.tensor_liouville_mem_lem_18 _ ht, (D.convexMeasureDef_370 x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem artin_galois_eq_lem_14 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toCoreArithmeticNs170.Hom (N i).toCoreArithmeticNs170)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N i) ((φ i hi).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) :
    ∃ Φ : M.toCoreArithmeticNs170.Hom Ω.toCoreArithmeticNs170, ∀ ι [Fintype ι] (S : M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (M := Ω) (Φ.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.tensor_liouville_eq_lem_674 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    convex_measure_nonempty_lem s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.core_arithmetic_eq_lem_25524 (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.convex_measure_eq_lem_4752 ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.convex_measure_eq_lem_2728 ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.tensor_liouville_eq_lem_266 ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.tensor_liouville_exists_lem_110 ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).core_arithmetic_eq_lem_4674 t A).trans (U.matrix_eq_lem_580 t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).matrix_fld_26 t A).trans (U.tensor_liouville_eq_of_matrix_lem_16 t _)⟩,
    fun ι _ S => ⟨(U.surj_eq_lem_26 ι _).trans ((tensor_liouville_eq_lem_56 (g := fun _ => ConvexMeasureNs826.matrixLinearDef_900 S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg ConvexMeasureNs826.matrixLinearDef_900 (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (tensor_liouville_eq_lem_642 _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem tensor_liouville_eq_lem_834 (U' : TensorLiouvilleNs96 𝒰 N' Ω') (d : ∀ i, ConvexMeasureNs826.ConvexMeasureNs2184 (N i) (N' i)) (D : ConvexMeasureNs826.ConvexMeasureNs2184 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.cls ι S) = U'.cls ι fun i => (d i).matrixLinearDef_1292 ι (S i))
    {x} (hx : CoreArithmeticNs236 𝒰 x) :
    D.convexMeasureDef_370 (U.lim x) = U'.lim fun i => (d i).convexMeasureDef_370 (x i) := by
  obtain ⟨V, hV, hl⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨V', hV', hl'⟩ := U'.tensor_liouville_eq_lem_674 fun i => (convex_measure_eq_lem_6134 (d i)).trans (h i)
  have hy : CoreArithmeticNs236 𝒰 fun i => (d i).convexMeasureDef_370 (x i) := FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall fun i => convex_measure_le_lem_2300 _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.tensor_liouville_eq_lem_834 V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem tensor_liouville_eq_lem_868 (U' : TensorLiouvilleNs96 𝒰 N' Ω') (d : ∀ i, ConvexMeasureNs826.ConvexMeasureNs2184 (N i) (N' i)) :
    ∃ D : ConvexMeasureNs826.ConvexMeasureNs2184 Ω Ω',
      (∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.cls ι S) = U'.cls ι fun i => (d i).matrixLinearDef_1292 ι (S i)) ∧
      ∀ x, CoreArithmeticNs236 𝒰 x → D.convexMeasureDef_370 (U.lim x) = U'.lim fun i => (d i).convexMeasureDef_370 (x i) := by
  obtain ⟨V, hV, -⟩ := U.tensor_liouville_eq_lem_674 h
  obtain ⟨V', hV', -⟩ := U'.tensor_liouville_eq_lem_674 fun i => (convex_measure_eq_lem_6134 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.tendsto_eq_lem_138 V' d
  have hD' : ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.cls ι S) = U'.cls ι fun i => (d i).matrixLinearDef_1292 ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.tensor_liouville_eq_lem_834 h U' d D hD' hx⟩
end TensorLiouvilleNs96
theorem CoreArithmeticNs236.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass_2 = 1) (hx : CoreArithmeticNs236 𝒰 x)
    (hy : CoreArithmeticNs236 𝒰 y) :
    CoreArithmeticNs236 𝒰 fun i => x i ⊞₂ y i := ConvexMeasureOneNs.TensorLiouvilleNs82.box hx hy
theorem CoreArithmeticNs236.const (x : M.F) : CoreArithmeticNs236 𝒰 (N := fun _ => M) fun _ => x :=
  FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (.of_forall fun _ => rfl)
theorem CoreArithmeticNs236.convex_measure_ne_zero_lem_122 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : CoreArithmeticNs236 𝒰 x)
    (h : ∀ i, (y i).schemes_curves_eq_lem_2 = (x i).schemes_curves_eq_lem_2) :
    CoreArithmeticNs236 𝒰 y := FilteredRingGrading.TensorLiouvilleNs82.convex_measure_ne_zero_lem_122 hx (.of_forall h)

structure TensorLiouvilleUltraNs2 (𝒰 : Ultrafilter I) (S T : MatrixLinearNs1402 K G) extends Ext S T where
  U : TensorLiouvilleNs96 𝒰 (fun _ => S.src.M) T.src.M
  U' : TensorLiouvilleNs96 𝒰 (fun _ => S.tgt.M) T.tgt.M
  prop_fld_886 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  prop_fld_2046 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  matrixLinearDef_1292 : ∀ ι [Fintype ι] A, T.d.matrixLinearDef_1292 ι (U.cls ι A) = U'.cls ι fun n => S.d.matrixLinearDef_1292 ι (A n)
private theorem tensor_liouville_eq_lem_60 {O : ConvexMeasureNs4 K G} {b : ConvexMeasureNs1594 G Ω} (U : TensorLiouvilleNs96 𝒰 (fun _ => O.M) Ω) (i : ConvexMeasureNs142 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.convexMeasureDef_370 x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.tensor_liouville_eq_lem_674 fun _ => O.one
  refine .trans ?_ ((V.tensor_liouville_eq_lem_750 (fun _ => (ConvexMeasureNs142.core_arithmetic_eq_lem_114 O.a).core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184) x).trans
    (hl _ (.const x)))
  exact FilteredRingGrading.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem tensor_liouville_exists_lem_28 (𝒰 : Ultrafilter I) (O : ConvexMeasureNs4 K G) :
    ∃ (P : ConvexMeasureNs4 K G) (U : TensorLiouvilleNs96 𝒰 (fun _ => O.M) P.M) (i : ConvexMeasureNs142 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := tensor_liouville_exists_lem_40 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.convex_measure_eq_lem_5202 (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.artin_galois_eq_lem_14 (fun _ => O.one) Set.univ univ_mem (fun _ _ => (ConvexMeasureNs142.core_arithmetic_eq_lem_114 O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.mass_2 fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem tensor_liouville_exists_lem_30 (𝒰 : Ultrafilter I) (S : MatrixLinearNs1402 K G) : ∃ T, Nonempty (TensorLiouvilleUltraNs2 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := tensor_liouville_exists_lem_28 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := tensor_liouville_exists_lem_28 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.tensor_liouville_eq_lem_868 (fun _ => S.src.one) U' fun _ => S.d.toConvexMeasureNs2184
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.zmod_eq_lem_226 g ι (B n))
  · rw [tensor_liouville_eq_lem_60 U i hi, tensor_liouville_eq_lem_60 U' i' hi']
    exact hl _ (.const x)
namespace TensorLiouvilleUltraNs2
variable {S T : MatrixLinearNs1402 K G} (E : TensorLiouvilleUltraNs2 𝒰 S T)
theorem tensor_liouville_eq_lem_556 (x) : E.i.convexMeasureDef_370 x = E.U.lim fun _ => x :=
  tensor_liouville_eq_lem_60 E.U E.i E.prop_fld_886 x
theorem tensor_liouville_eq_lem_164 (x) : E.i'.convexMeasureDef_370 x = E.U'.lim fun _ => x :=
  tensor_liouville_eq_lem_60 E.U' E.i' E.prop_fld_2046 x
theorem tensor_liouville_eq_lem_812 (g) {x} (hx : CoreArithmeticNs236 𝒰 x) :
    T.src.a.convexMeasureDef_370 g (E.U.lim x) = E.U.lim fun n => S.src.a.convexMeasureDef_370 g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.tensor_liouville_eq_lem_674 fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.convexMeasureDef_370 g (x n)) (hx.convex_measure_ne_zero_lem_122 fun n => ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ (x n))]
  exact V.tensor_liouville_eq_lem_812 (b := ⟨T.src.a.toConvexMeasureNs1594, T.src.a.matrixLinearDef_900⟩) (fun _ => S.src.a.matrixLinearDef_900 g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem tensor_liouville_eq_lem_362 {x} (hx : CoreArithmeticNs236 𝒰 x) : T.d.convexMeasureDef_370 (E.U.lim x) = E.U'.lim fun n => S.d.convexMeasureDef_370 (x n) :=
  E.U.tensor_liouville_eq_lem_834 (fun _ => S.src.one) E.U' (fun _ => S.d.toConvexMeasureNs2184) T.d.toConvexMeasureNs2184 E.matrixLinearDef_1292 hx
end TensorLiouvilleUltraNs2

end PlacedTensorLiouville.MatrixLinearNs370
