module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFamilyLogAbsLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart13
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoExpLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardEventually8
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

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
    R.C.ConvexMeasureNs26 (R.U (core_arithmetic_prop_lem_12 S h)) ∧ Tendsto (fun J => ConvexMeasureNs826.matrixLinearDef_900 (S J)) σ.𝒰 (𝓝 (R.C.artinGaloisDef_56 (R.U (core_arithmetic_prop_lem_12 S h)))) :=
  ⟨tendsto_eq_lem_108 R h, convex_measure_eq_lem_4472 R h ▸ tendsto_eq_lem_470 S⟩
theorem convex_measure_le_of_tendsto_lem_6 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) (h' : ∀ J, A.ConvexMeasureNs104 (S' J))
    (e : Tendsto (fun J => ConvexMeasureNs2062.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (core_arithmetic_prop_lem_12 S h) ≤ R.U (core_arithmetic_prop_lem_12 S' h') :=
  (convex_measure_eq_of_tendsto_lem_20 R h h' e).ge.trans (R.mono (convex_measure_le_lem_6 _ _ fun _ => inf_le_right))
theorem convex_measure_eq_lem_190 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (l' : ConvexMeasureNs644 A σ) :
    ∃ l'' : ConvexMeasureNs644 A σ, l''.ConvexMeasureFamilyNs ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨sum_eq_lem_52 l l', h.mono (convex_measure_le_lem_2706 l l'), convex_measure_le_lem_1228 R l l'⟩
theorem convex_measure_exists_lem_48 {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) :
    ∃ l'' : ConvexMeasureNs644 A σ, l''.ConvexMeasureFamilyNs ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨exp_le_of_measurable_lem l l', h.exp_le_of_measurable_lem h', convex_measure_le_lem_3706 R h h'⟩
theorem ConvexMeasureFamilyNs.mvpolyPolyDef_12 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (ϑ : ℝ) : (mvpolyPolyDef_12 ϑ l).ConvexMeasureFamilyNs := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (convex_measure_le_lem_3528 o (by linarith)).trans ((convex_measure_le_lem_3572 (-φ) ϑ o).2.trans (mono_le_lem_8 ϑ hφ))⟩
theorem ConvexMeasureFamilyNs.matrix_linear_eq_lem_120 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : (matrix_linear_eq_lem_120 g l).ConvexMeasureFamilyNs := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, convex_measure_eq_lem_3182 (A := A) (σ := σ) g ▸ convex_measure_le_lem_2636 g hφ⟩

def points_2 : Set R.C.X := {x | ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ x.pt.1 = R.U l}
private theorem schemes_curves_eq_lem_248 : R.C.CoreArithmeticNs50 {n | ∃ l : ConvexMeasureNs644 A σ, l.ConvexMeasureFamilyNs ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (convex_measure_eq_lem_190 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (convex_measure_exists_lem_48 R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  tensorPower := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvpolyPolyDef_12 (-ϑ), (neg_neg ϑ ▸ R.prop_fld_1348 (-ϑ) l :).symm⟩
  ne := ⟨_, o, convex_measure_le_lem_3050, rfl⟩
theorem abs_eq_zero_lem_84 : ConvexMeasureNs650 (closure (points_2 R)) := (schemes_curves_eq_lem_248 R).abs_mem_lem_244
theorem abs_eq_zero_lem_294 {x : R.C.X} (hx : x ∈ closure (points_2 R)) (h0 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0) :
    x ∈ closure {x' ∈ points_2 R | R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x'.pt.1 = 0} :=
  (schemes_curves_eq_lem_248 R).abs_eq_zero_lem_294 hx h0

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (𝔘 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem convex_measure_exists_lem_504 : mass_2 𝔏 = 1 := by
  rw [mass_2, ← 𝔘.tensor_liouville_eq_lem_266]
  exact tendsto_nhds_unique (𝔘.tendsto_eq_lem_292 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem convex_measure_eq_lem_4582 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.ConvexMeasureNs104 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word sum_ne_zero_of_abs_lem using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (ConvexMeasureNs2062.convex_measure_eq_lem_270 (tendsto_nhds_unique (𝔘.tendsto_eq_lem_616 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun J => (sum_ne_zero_of_abs_lem J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem MatrixStruct76 : ∃ IsPolynomialRingsExistsPred102 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)) ∧ (∀ S, R.C.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S) ∧
    ∀ S (h : ∀ J, A.ConvexMeasureNs104 (S J)), IsPolynomialRingsExistsPred102 (𝔘.cls S) = R.U (core_arithmetic_prop_lem_12 S h) := by
  choose rep word cls using convex_measure_eq_lem_4582 𝔘
  refine ⟨⟨fun S => R.U (core_arithmetic_prop_lem_12 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendsto_eq_lem_12 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact convex_measure_le_of_tendsto_lem_6 R _ _ (𝔘.tendsto_iff_lem_10.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendsto_eq_lem_12 R _ (word S)).2 (𝔘.tendsto_eq_lem_292 (rep S))).trans (congrArg val (cls S))
  · exact convex_measure_le_of_tendsto_lem_6 R _ _ (𝔘.tendsto_iff_lem_10.1 (cls _).le)
  · exact convex_measure_le_of_tendsto_lem_6 R _ _ (𝔘.tendsto_iff_lem_10.1 (cls _).ge)
def IsConvexMeasureExistsPred132 : Place 𝔏 := Place.convexMeasureDef_302 R.C (convex_measure_exists_lem_504 𝔘) (MatrixStruct76 R 𝔘).choose (MatrixStruct76 R 𝔘).choose_spec.1
  (MatrixStruct76 R 𝔘).choose_spec.2.1
private theorem convex_measure_exists_lem_298 (β : ℝ) (S : 𝔏) : ∃ l, R.C.tensorPower (-β) ((IsConvexMeasureExistsPred132 R 𝔘).IsPolynomialRingsExistsPred102 S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := convex_measure_eq_lem_4582 𝔘 S
  exact ⟨mvpolyPolyDef_12 β (core_arithmetic_prop_lem_12 S h), (congrArg (R.C.tensorPower (-β)) ((MatrixStruct76 R 𝔘).choose_spec.2.2 S h)).trans (R.prop_fld_1348 β _).symm⟩
private theorem convex_measure_mem_lem_382 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.ConvexMeasureNs78 r) :
    (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R) := by
  have lub := (IsConvexMeasureExistsPred132 R 𝔘).prop_fld_572 y hy
  have low : R.U (mvpolyPolyDef_12 (-r) o) ≤ ((IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, Place.core_arithmetic_eq_lem_14748]
    exact (R.prop_fld_1348 (-r) o).trans (congrArg _ R.prop_fld_522)
  refine (schemes_curves_eq_lem_248 R).abs_mem_lem (φ := r) (lub.2 ?_) ⟨_, ⟨_, convex_measure_le_lem_3050.mvpolyPolyDef_12 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (IsConvexMeasureExistsPred132 R 𝔘).pure (y.step β)
      exact ((Closed2.submodule_abs_le_lem_32 _ pure.1 Closed2.convex_measure_le_lem_1412).2 (pure.2.1.trans_eq (Closed2.matrix_mem_lem_262 _))).trans
        (Closed2.convex_measure_le_lem_3892 (neg_le_neg h) Closed2.convex_measure_le_lem_1412)
    · simp only [hr.high _ h, Place.matrix_eq_lem_1346, Closed2.convex_measure_mem_lem_446]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := convex_measure_exists_lem_298 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := convex_measure_eq_lem_190 R (convex_measure_le_lem_3050.mvpolyPolyDef_12 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem abs_mem_lem_14 (y : FilteredRingGrading 𝔏) : (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R) := by
  have dense : y ∈ closure {y : FilteredRingGrading 𝔏 | (IsConvexMeasureExistsPred132 R 𝔘).val_fld_6074 y ∈ closure (points_2 R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, sum_ne_zero_of_abs_lem⟩ := y.convex_measure_exists_lem_16 hε
      ⟨y', convex_measure_mem_lem_382 R 𝔘 fin hr, sum_ne_zero_of_abs_lem⟩
  exact (isClosed_closure.preimage (IsConvexMeasureExistsPred132 R 𝔘).cont_fld).closure_subset dense
def norm_iff_lem : Place 𝔏 :=
  { IsConvexMeasureExistsPred132 R 𝔘 with
    B := closure (points_2 R), convex_measure_eq_of_closed_lem := abs_eq_zero_lem_84 R, core_arithmetic_le_lem_4640 := abs_mem_lem_14 R 𝔘 }
theorem convex_measure_exists_lem_266 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.ConvexMeasureNs104 (S J)) : (norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (𝔘.cls S) = R.U (core_arithmetic_prop_lem_12 S h) :=
  (MatrixStruct76 R 𝔘).choose_spec.2.2 S h

private theorem convex_measure_eq_lem_6046 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have matrixLinearDef_900 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.prop_fld_1460 (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.convex_measure_eq_lem_2872 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [matrixLinearDef_900, matrixLinearDef_900, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.prop_fld_402, matrixLinearDef_900]
  · rw [← 𝔘.tensor_liouville_eq_lem_266, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).matrix_linear_eq_lem_13016)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).matrix_linear_eq_lem_1646 _ _)

theorem convex_measure_exists_lem_92 (a : R.C.ConvexMeasureNs1594 (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)) (ha : ∀ g l, a.app g (R.U l) = R.U (matrix_linear_eq_lem_120 g l)) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : FilteredRingGrading 𝔏 → FilteredRingGrading 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (norm_iff_lem R 𝔘).nu_2 (γ y) = a.convexMeasureDef_598 g ((norm_iff_lem R 𝔘).nu_2 y) ∧
        (norm_iff_lem R 𝔘).b (γ y) (a.convexMeasureDef_598 g n) = (norm_iff_lem R 𝔘).b y n := by
  obtain ⟨γ₀, cls, core_arithmetic_eq_lem_15176, ht, hi⟩ := convex_measure_eq_lem_6046 𝔘 g
  have iso : Isometry (FilteredRingGrading.convex_measure_prop_lem_10 γ₀ core_arithmetic_eq_lem_15176 ht) := .of_dist_eq (FilteredRingGrading.convex_measure_eq_lem_2182 γ₀ core_arithmetic_eq_lem_15176 ht hi)
  have IsPolynomialRingsExistsPred102 : ∀ S, (norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 (γ₀ S) = a.app g ((norm_iff_lem R 𝔘).IsPolynomialRingsExistsPred102 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := convex_measure_eq_lem_4582 𝔘 S
    rw [cls, convex_measure_exists_lem_266 R 𝔘 S h, convex_measure_exists_lem_266 R 𝔘 _ fun J => convex_measure_mem_lem_258 _ (h J), ha, convex_measure_eq_lem_1392]
  refine ⟨γ₀, FilteredRingGrading.convex_measure_prop_lem_10 γ₀ core_arithmetic_eq_lem_15176 ht, cls, fun _ _ => rfl, iso, (norm_iff_lem R 𝔘).convex_measure_eq_of_cont_lem_46 _ (a.convex_measure_eq_lem_5640 g) _
    iso.continuous (FilteredRingGrading.convex_measure_eq_zero_lem_1044 γ₀ core_arithmetic_eq_lem_15176 ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_2214]
    rfl
  · have lub := (norm_iff_lem R 𝔘).prop_fld_572 (FilteredRingGrading.convex_measure_prop_lem_10 γ₀ core_arithmetic_eq_lem_15176 ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [FilteredRingGrading.convex_measure_eq_lem_466, IsPolynomialRingsExistsPred102] at lub
    refine Chain2.ext (Subtype.ext (a.convex_measure_eq_lem_6054 g (fun β => R.C.submodule_lt_lem_10 _ _ ((norm_iff_lem R 𝔘).pure _).1)
      (R.C.prop_fld_1106 _ ((norm_iff_lem R 𝔘).val_fld_6074 y).pt.2) (R.C.prop_fld_1106 _ ((norm_iff_lem R 𝔘).val_fld_6074 _).pt.2) ((norm_iff_lem R 𝔘).prop_fld_572 y hy) ?_))
    simp only [a.tensorPower g _ _ ((norm_iff_lem R 𝔘).pure _).1]
    exact lub
theorem convex_measure_mem_lem_158 (a : R.C.ConvexMeasureNs1594 (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)) (ha : ∀ g l, a.app g (R.U l) = R.U (matrix_linear_eq_lem_120 g l)) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16)
    {x : R.C.X} (hx : x ∈ closure (points_2 R)) : a.convexMeasureDef_598 g x ∈ closure (points_2 R) :=
  map_mem_closure (a.convex_measure_eq_lem_5640 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨matrix_linear_eq_lem_120 g l, h.matrix_linear_eq_lem_120 g, (congrArg (a.app g) e).trans (ha g l)⟩

end ConvexMeasureNs644
end PlacedTensorLiouville
