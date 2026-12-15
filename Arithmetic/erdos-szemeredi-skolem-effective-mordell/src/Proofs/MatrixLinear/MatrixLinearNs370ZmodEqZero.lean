module

public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

def IsZmodEqZeroPred6 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : PolynomialRingsNs232 p) : towerBound → ({d : ArtinGaloisStruct14 p // IsSuppSubsetPred2 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => sum_eq_lem_32 p ι d.1 ω

namespace ConvexMeasureNs524
theorem polynomial_rings_le_lem_14 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem matrix_linear_eq_of_disjoint_lem_2 [W.IsDense] {Γ : Type} {Z : towerBound → Γ} {I J : Finset CombinatoricsGraphNs16} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (hd : Disjoint I J) : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 J)) ⊞₂ convexMeasureDef_424 W (I ∪ J) = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ convexMeasureDef_424 W I := by
  have matrix_eq_zero_lem_168 : DependsOn (IsPrimeLePred116 J) (J : Set CombinatoricsGraphNs16) := convex_measure_iff_lem_274.2 le_rfl
  have matrix_linear_eq_lem_3368 := disjoint_eq_lem_36 (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, ConvexMeasureConeNs26 (I ∪ J) y → CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_424 W (I ∪ J)) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J))) y := fun hy =>
    ConvexMeasureNs1122.symm ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hy.polynomial_rings_prop_lem_2038)
  rw [(convex_measure_eq_zero_lem_1022 (convex_measure_prop_of_disjoint_lem_2 IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 hd)).1, convex_measure_eq_of_disjoint_lem_68 hd]
  exact ConvexMeasureNs1122.convex_measure_eq_lem_18 ((convex_measure_eq_lem_5090 _ _).trans matrix_linear_eq_lem_3368)
    (par (((convex_measure_eq_lem_6708 ⟨I, IsConvexMeasureExistsPred82⟩).convex_measure_prop_lem_1182 IsConvexMeasureExistsPred82).mono Finset.subset_union_left))
    (par (((convex_measure_eq_lem_6708 ⟨J, matrix_eq_zero_lem_168⟩).convex_measure_prop_lem_1182 matrix_eq_zero_lem_168).mono Finset.subset_union_right))

theorem matrix_linear_eq_lem_4152 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) : g • convexMeasureDef_424 W I = convexMeasureDef_424 W I :=
  (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨g, I⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 I) hg.convex_measure_eq_lem_6970.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def core_arithmetic_le_lem_6 (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CombinatoricsGraphNs16 := s.image fun l => val_iff_lem_8 p (ι l)
def forms (S : Set (ArtinGaloisStruct14 p)) : towerBound → (S → ZMod p) := fun ω d => sum_eq_lem_32 p ι d.1 ω
def hyp (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : Set (ArtinGaloisStruct14 p) := {d | d.support ⊆ s ∧ φ d = 0}
def ConvexMeasureNs78 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def IsMatrixLinearIffPred128 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp s φ)) ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι s)

theorem matrix_linear_iff_lem_1176 {i : ℕ} {φ : PolynomialRingsNs232 p} :
    ConvexMeasureNs78 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [ConvexMeasureNs78]

omit [Fact p.Prime] in
theorem prime_disjoint_eq_lem (s t : Finset ℕ) : core_arithmetic_le_lem_6 p ι (s ∪ t) = core_arithmetic_le_lem_6 p ι s ∪ core_arithmetic_le_lem_6 p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjoint_zmod_eq_lem_2 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (core_arithmetic_le_lem_6 p ι s) (core_arithmetic_le_lem_6 p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem zmod_eq_lem_400 (d : ArtinGaloisStruct14 p) (ω : towerBound) :
    sum_eq_lem_32 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => artinGaloisDef_50 p (ι l) ω) d := rfl
theorem combinatorics_graph_iff_lem_426 {l : ℕ} {ω ω' : towerBound} : artinGaloisDef_50 p l ω = artinGaloisDef_50 p l ω' ↔ ω (val_iff_lem_8 p l) = ω' (val_iff_lem_8 p l) := by
  have h : Setoid.ker (artinGaloisDef_50 p l) = coreArithmeticDef_826 {val_iff_lem_8 p l} := convex_measure_lt_lem_230 polynomial_rings_le_lem_14 l
  simpa [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488] using Setoid.ext_iff.1 h ω ω'
theorem matrix_linear_iff_lem_726 {s : Finset ℕ} {ω ω' : towerBound} :
    IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι s) ω = IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι s) ω' ↔ ∀ l ∈ s, artinGaloisDef_50 p (ι l) ω = artinGaloisDef_50 p (ι l) ω' := by
  simp only [combinatorics_graph_iff_lem_426]
  exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.trans Finset.forall_mem_image

variable {ι}
theorem matrix_linear_eq_of_supp_lem_12 {d : ArtinGaloisStruct14 p} {ω ω' : towerBound} (h : ∀ l ∈ d.support, artinGaloisDef_50 p (ι l) ω = artinGaloisDef_50 p (ι l) ω') :
    sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem matrix_linear_prop_of_supp_lem {d : ArtinGaloisStruct14 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (sum_eq_lem_32 p ι d) (core_arithmetic_le_lem_6 p ι s : Set CombinatoricsGraphNs16) := fun _ _ e => matrix_linear_eq_of_supp_lem_12 fun _ hl =>
  combinatorics_graph_iff_lem_426.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem matrix_linear_eq_lem_1866 (d : ArtinGaloisStruct14 p) : Loc (sum_eq_lem_32 p ι d) := ⟨_, matrix_linear_prop_of_supp_lem subset_rfl⟩
theorem submodule_zmod_mem_lem_6 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : DependsOn (forms ι (hyp s φ)) (core_arithmetic_le_lem_6 p ι s : Set CombinatoricsGraphNs16) :=
  fun _ _ e => funext fun d => matrix_linear_prop_of_supp_lem d.2.1 e
theorem matrix_linear_eq_of_submodule_zmod_lem_8 {S : Set (ArtinGaloisStruct14 p)} {ω ω' : towerBound} (h : ∀ d ∈ S, sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω') {d : ArtinGaloisStruct14 p}
    (hd : d ∈ Submodule.span (ZMod p) S) : sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω' := by
  simp only [zmod_eq_lem_400] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem matrix_linear_eq_of_submodule_zmod_lem_16 {S : Set (ArtinGaloisStruct14 p)} {d : ArtinGaloisStruct14 p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    IsMvpolyPolyIdealEqZeroPred12 W (forms ι S) = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) :=
  convex_measure_eq_lem_5488 (fun _ _ e => funext fun d' => matrix_linear_eq_of_submodule_zmod_lem_8 (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem matrix_linear_exists_lem_12 {φ : PolynomialRingsNs232 p} {d : ArtinGaloisStruct14 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem matrix_linear_eq_lem_4710 {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp (s ∪ t) φ)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (forms ι (hyp s φ)) (IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι t))) := by
  refine convex_measure_eq_lem_5488 (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have log_eventually_lem_8 : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have sum_ne_zero_of_abs_lem : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, matrix_linear_exists_lem_12 fun l hl => h l (log_eventually_lem_8 l hl), add_zero] at ker
    change sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω'
    rw [← sum, zmod_eq_lem_1160]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, sum_ne_zero_of_abs_lem⟩)
      (matrix_linear_eq_of_supp_lem_12 fun l hl => (matrix_linear_iff_lem_726 ι).1 (congrArg Prod.snd e) l (log_eventually_lem_8 l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (matrix_linear_iff_lem_726 ι).2 fun l hl => ?_
    rw [← matrix_linear_eq_lem_716]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem matrix_linear_eq_lem_9850 (g : convexMeasureDef_312) (s : Finset ℕ) (φ : PolynomialRingsNs232 p) :
    g • IsMatrixLinearIffPred128 W ι s φ = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (forms ι (hyp s φ))) ⊞₂ g • convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι s) := by
  rw [IsMatrixLinearIffPred128, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g ⟨_, submodule_zmod_mem_lem_6 s φ⟩]
theorem matrix_linear_eq_of_supp_lem_22 {d : ArtinGaloisStruct14 p} {s : Finset ℕ} (h : d.support ⊆ s) : ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d)) :=
  (convex_measure_eq_lem_6708 (matrix_linear_eq_lem_1866 d)).convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_lem h)
theorem matrix_linear_eq_lem_8262 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp s φ))) :=
  (convex_measure_eq_lem_6708 ⟨_, submodule_zmod_mem_lem_6 s φ⟩).convex_measure_prop_lem_1182 (submodule_zmod_mem_lem_6 s φ)
theorem matrix_linear_eq_lem_10510 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs26 I (convexMeasureDef_424 W I) := convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
theorem matrix_linear_eq_lem_8038 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs14 (convexMeasureDef_424 W I) := convex_measure_eq_lem_858 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
theorem matrix_linear_eq_lem_12910 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMatrixLinearIffPred128 W ι s φ) :=
  (closed_disjoint_abs_exists_lem _).1.box _ (matrix_linear_eq_lem_8262 s φ) _ (matrix_linear_eq_lem_10510 _)

variable [W.IsDense]
theorem matrix_linear_eq_lem_6498 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : ConvexMeasureConeNs14 (IsMatrixLinearIffPred128 W ι s φ) := by
  have top : DependsOn (IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι s)) (core_arithmetic_le_lem_6 p ι s : Set CombinatoricsGraphNs16) := convex_measure_iff_lem_274.2 le_rfl
  simpa [IsMatrixLinearIffPred128] using (convex_measure_prop_lem_938 (disjoint_eq_lem_36 (core_arithmetic_le_lem_6 p ι s)) ⟨convex_measure_eq_lem_3042 ⟨_, top⟩, (convex_measure_eq_lem_6708 ⟨_, top⟩).convex_measure_eq_lem_4508 ⟨_, top⟩⟩
    ⟨matrix_linear_eq_lem_8038 _, _, matrix_linear_eq_lem_10510 _⟩ (convex_measure_eq_lem_3042 ⟨_, submodule_zmod_mem_lem_6 s φ⟩) (matrix_linear_eq_lem_8262 s φ).polynomial_rings_prop_lem_2038 1).2
theorem matrix_linear_eq_lem_3046 {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (hs : ConvexMeasureNs78 s φ) (ht : ConvexMeasureNs78 t φ) :
    IsMatrixLinearIffPred128 W ι s φ = IsMatrixLinearIffPred128 W ι t φ := by
  have submodule_mem_lem_284 : ∀ {s : Finset ℕ} (t : Finset ℕ), ConvexMeasureNs78 s φ → IsMatrixLinearIffPred128 W ι (s ∪ t) φ = IsMatrixLinearIffPred128 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, IsMatrixLinearIffPred128, matrix_linear_eq_lem_4710 fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      prime_disjoint_eq_lem, matrix_linear_eq_of_disjoint_lem_2 (submodule_zmod_mem_lem_6 s φ) (disjoint_zmod_eq_lem_2 ι Finset.disjoint_sdiff), IsMatrixLinearIffPred128]
  rw [← submodule_mem_lem_284 t hs, ← submodule_mem_lem_284 s ht, Finset.union_comm]
end ConvexMeasureNs524

end PlacedTensorLiouville.MatrixLinearNs370
