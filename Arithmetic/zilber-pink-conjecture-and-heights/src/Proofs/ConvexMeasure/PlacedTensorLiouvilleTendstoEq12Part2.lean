module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleFamilyLogAbsLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoExpLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardEventually8Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem tendsto_eq_lem_12 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    R.C.ConvexMeasureNs26 (R.U (core_arithmetic_prop_lem_12 S h)) ∧
      Tendsto (fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J)) σ.𝒰 (𝓝 (R.C.artinGaloisDef_56 (R.U (core_arithmetic_prop_lem_12 S h)))) := by
  exact ⟨tendsto_eq_lem_108 R h, convex_measure_eq_lem_4472 R h ▸ tendsto_eq_lem_470 S⟩
theorem convex_measure_le_of_tendsto_lem_6 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (e : Tendsto (fun J => ConvexMeasureNs2062.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (core_arithmetic_prop_lem_12 S h) ≤ R.U (core_arithmetic_prop_lem_12 S' h') := by
  exact convex_measure_eq_of_tendsto_lem_20 R h h' e ▸ R.mono (convex_measure_le_lem_6 _ _ fun _ => inf_le_right)
theorem convex_measure_eq_lem_190 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (l' : ConvexMeasureNs644 A σ) :
    ∃ l'' : ConvexMeasureNs644 A σ, l''.ConvexMeasureFamilyNs ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨sum_eq_lem_52 l l', h.mono (convex_measure_le_lem_2706 l l'), convex_measure_le_lem_1228 R l l'⟩
theorem convex_measure_exists_lem_48 {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) :
    ∃ l'' : ConvexMeasureNs644 A σ, l''.ConvexMeasureFamilyNs ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨exp_le_of_measurable_lem l l', h.exp_le_of_measurable_lem h', convex_measure_le_lem_3706 R h h'⟩
theorem ConvexMeasureFamilyNs.mvpolyPolyDef_12 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (ϑ : ℝ) : (mvpolyPolyDef_12 ϑ l).ConvexMeasureFamilyNs := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (convex_measure_le_lem_3572 (-φ) ϑ o).2.trans (mono_le_lem_8 ϑ hφ)⟩
theorem ConvexMeasureFamilyNs.matrix_linear_eq_lem_120 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : (matrix_linear_eq_lem_120 g l).ConvexMeasureFamilyNs := by
  exact h.imp fun φ hφ => (convex_measure_le_lem_2636 g hφ).trans' (congrArg (ConvexMeasureNs644.mvpolyPolyDef_12 (-φ)) (convex_measure_eq_lem_3182 g)).ge
def points_2 : Set R.C.X := {x | ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ x.pt.1 = R.U l}
private theorem schemes_curves_eq_lem_248 : R.C.CoreArithmeticNs50 {n | ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, convex_measure_le_lem_3050, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (convex_measure_eq_lem_190 R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (convex_measure_exists_lem_48 R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.mvpolyPolyDef_12 (-ϑ), (neg_neg ϑ ▸ R.prop_fld_1348 (-ϑ) l).symm⟩
theorem abs_eq_zero_lem_84 : ConvexMeasureNs650 (closure (points_2 R)) := by
  exact (schemes_curves_eq_lem_248 R).abs_mem_lem_244
theorem abs_eq_zero_lem_294 {x : R.C.X} (hx : x ∈ closure (points_2 R))
    (h0 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0) :
    x ∈ closure {x' ∈ points_2 R | R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x'.pt.1 = 0} := by
  exact (schemes_curves_eq_lem_248 R).abs_eq_zero_lem_294 hx h0
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (𝔘 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem convex_measure_exists_lem_504 : mass_2 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.tendsto_eq_lem_452 (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem convex_measure_eq_lem_4582 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (ConvexMeasureNs2062.convex_measure_eq_lem_270 (tendsto_nhds_unique (𝔘.tendsto_eq_lem_616 S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) ?_
    (by simpa using σ.tendsto_abs_eventually_lem 1)
  filter_upwards [σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168
  refine (hd J).le.trans ?_
  rw [abs_of_pos matrix_eq_zero_lem_168]
  exact inv_anti₀ matrix_eq_zero_lem_168 (by linarith)
theorem MatrixStruct76 : ∃ IsPolynomialRingsExistsPred102 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)) ∧
    (∀ S, R.C.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S) ∧
    ∀ S (h : ∀ J, A.ConvexMeasureNs104 (S J)), IsPolynomialRingsExistsPred102 (𝔘.cls S) = R.U (core_arithmetic_prop_lem_12 S h) := by
  choose rep hw hc using convex_measure_eq_lem_4582 𝔘
  exact ⟨⟨fun S => R.U (core_arithmetic_prop_lem_12 (rep S) (hw S)), fun S S' hS => convex_measure_le_of_tendsto_lem_6 R _ _
    (𝔘.tendsto_iff_lem_10.1 (by simpa only [hc] using hS))⟩, fun S => tendsto_eq_lem_108 R _,
    fun S => (convex_measure_eq_lem_4472 R _).trans ((𝔘.prop_fld_402 _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (convex_measure_le_of_tendsto_lem_6 R _ _ (𝔘.tendsto_iff_lem_10.1 (hc _).le))
      (convex_measure_le_of_tendsto_lem_6 R _ _ (𝔘.tendsto_iff_lem_10.1 (hc _).ge))⟩
def IsConvexMeasureExistsPred132 : Place 𝔏 := Place.convexMeasureDef_302 R.C (convex_measure_exists_lem_504 𝔘) (MatrixStruct76 R 𝔘).choose
  (MatrixStruct76 R 𝔘).choose_spec.1
  (MatrixStruct76 R 𝔘).choose_spec.2.1
private theorem convex_measure_exists_lem_298 (β : ℝ) (S : 𝔏) : ∃ l, R.C.tensorPower (-β) ((IsConvexMeasureExistsPred132 R 𝔘).IsPolynomialRingsExistsPred102 S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := convex_measure_eq_lem_4582 𝔘 S
  exact ⟨mvpolyPolyDef_12 β (core_arithmetic_prop_lem_12 S' h),
    (congrArg _ ((MatrixStruct76 R 𝔘).choose_spec.2.2 S' h)).trans (R.prop_fld_1348 β _).symm⟩
private theorem convex_measure_mem_lem_382 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.ConvexMeasureNs78 r) :
    (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R) := by
  have h_step_hyp_58524 : ∀ ϑ (l : ConvexMeasureNs644 A σ), R.U (mvpolyPolyDef_12 ϑ l) = R.C.tensorPower (-ϑ) (R.U l) := R.prop_fld_1348
  have IsAbsEqPred44 : R.U (o : ConvexMeasureNs644 A σ) = R.C.o := R.prop_fld_522
  have lub := (IsConvexMeasureExistsPred132 R 𝔘).prop_fld_572 y hy
  have lo : R.U (mvpolyPolyDef_12 (-r) o) ≤ ((IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (IsConvexMeasureExistsPred132 R 𝔘).core_arithmetic_eq_lem_14748, h_step_hyp_58524, IsAbsEqPred44] <;> rfl⟩
  refine (schemes_curves_eq_lem_248 R).abs_mem_lem (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.tensorPower (-β) ((MatrixStruct76 R 𝔘).choose (y.step β)) ≤ R.C.tensorPower (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := convex_measure_eq_lem_4582 𝔘 (y.step β)
      rw [← e, (MatrixStruct76 R 𝔘).choose_spec.2.2 S h, ← h_step_hyp_58524, ← IsAbsEqPred44, ← h_step_hyp_58524]
      exact R.mono ((mono_le_lem_8 β (tendsto_le_lem_38 h)).trans (convex_measure_le_lem_3528 o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (IsConvexMeasureExistsPred132 R 𝔘).matrix_eq_lem_1346).trans (Closed2.convex_measure_mem_lem_446 _)).le.trans bot_le
  · obtain ⟨l, e⟩ := convex_measure_exists_lem_298 R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := convex_measure_eq_lem_190 R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem abs_mem_lem_14 (y : FilteredRingGrading 𝔏) : (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R) := by
  have cl : IsClosed {y | (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R)} :=
    isClosed_closure.preimage (IsConvexMeasureExistsPred132 R 𝔘).cont_fld
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := FilteredRingGrading.convex_measure_exists_lem_16 y hε; ⟨z, convex_measure_mem_lem_382 R 𝔘 hz hr, d⟩)
def norm_iff_lem : Place 𝔏 :=
  { IsConvexMeasureExistsPred132 R 𝔘 with
    B := closure (points_2 R), convex_measure_eq_of_closed_lem := abs_eq_zero_lem_84 R, core_arithmetic_le_lem_4640 := abs_mem_lem_14 R 𝔘 }
theorem convex_measure_exists_lem_266 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    (norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (𝔘.cls S) = R.U (core_arithmetic_prop_lem_12 S h) := by
  exact (MatrixStruct76 R 𝔘).choose_spec.2.2 S h
private theorem convex_measure_eq_lem_6046 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.convex_measure_eq_lem_2872 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, A.prop_fld_1460, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.prop_fld_402, ConvexMeasureNs826.convex_measure_eq_lem_1920, A.prop_fld_1460]
  · rw [← 𝔘.tensor_liouville_eq_lem_266, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem convex_measure_exists_lem_92 (a : R.C.ConvexMeasureNs1594 (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)) (ha : ∀ g l, a.app g (R.U l) = R.U (matrix_linear_eq_lem_120 g l))
    (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : FilteredRingGrading 𝔏 → FilteredRingGrading 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (norm_iff_lem R 𝔘).nu_2 (γ y) = a.convexMeasureDef_598 g ((norm_iff_lem R 𝔘).nu_2 y) ∧
        (norm_iff_lem R 𝔘).b (γ y) (a.convexMeasureDef_598 g n) = (norm_iff_lem R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, core_arithmetic_eq_lem_15176, ht, hi⟩ := convex_measure_eq_lem_6046 𝔘 g
  have h_step_hyp_40868 : ∀ S, (norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (γ₀ S) = a.app g ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := convex_measure_eq_lem_4582 𝔘 S
    rw [h₀, convex_measure_exists_lem_266 R 𝔘 _ (fun J => convex_measure_mem_lem_258 _ (h J)), convex_measure_exists_lem_266 R 𝔘 S h, ha, convex_measure_eq_lem_1392]
  refine ⟨γ₀, FilteredRingGrading.convex_measure_prop_lem_10 γ₀ core_arithmetic_eq_lem_15176 ht, h₀, fun _ _ => rfl, FilteredRingGrading.convex_measure_eq_lem_2924 γ₀ core_arithmetic_eq_lem_15176 ht hi,
    fun y n => (norm_iff_lem R 𝔘).convex_measure_eq_of_cont_lem_46 _ (a.convex_measure_eq_lem_5640 g) _
      (FilteredRingGrading.convex_measure_eq_lem_2924 γ₀ core_arithmetic_eq_lem_15176 ht hi).continuous
      (FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_2214]
    rfl
  · have hy' : (Set.range (FilteredRingGrading.convex_measure_prop_lem_10 γ₀ core_arithmetic_eq_lem_15176 ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine Chain2.ext (Subtype.ext (a.convex_measure_eq_lem_6054 g
      (fun β => R.C.submodule_lt_lem_10 _ _ ((norm_iff_lem R 𝔘).pure _).1)
      (R.C.prop_fld_1106 _ ((norm_iff_lem R 𝔘).val_fld_6074 y).pt.2) (R.C.prop_fld_1106 _ ((norm_iff_lem R 𝔘).val_fld_6074 _).pt.2)
      ((norm_iff_lem R 𝔘).prop_fld_572 y hy) ?_))
    simp only [a.tensorPower g _ _ ((norm_iff_lem R 𝔘).pure _).1, ← h_step_hyp_40868]
    exact (norm_iff_lem R 𝔘).prop_fld_572 _ hy'
theorem convex_measure_mem_lem_158 (a : R.C.ConvexMeasureNs1594 (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)) (ha : ∀ g l, a.app g (R.U l) = R.U (matrix_linear_eq_lem_120 g l))
    (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)
    {x : R.C.X} (hx : x ∈ closure (points_2 R)) : a.convexMeasureDef_598 g x ∈ closure (points_2 R) := by
  exact map_mem_closure (a.convex_measure_eq_lem_5640 g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.matrix_linear_eq_lem_120 g, by rw [← ha, ← e]; rfl⟩
end ConvexMeasureNs644
end PlacedTensorLiouville
