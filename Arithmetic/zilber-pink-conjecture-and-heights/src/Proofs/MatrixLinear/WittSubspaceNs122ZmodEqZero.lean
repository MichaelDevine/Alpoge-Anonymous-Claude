module

public import Proofs.ConvexMeasure.ConvexMeasureNs198PrimeZmod40

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (core_arithmetic_le_lem_6 convex_measure_eq_lem_6070)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_5488 convex_measure_eq_zero_lem_1022 PolynomialRingsNs232 IsSuppSubsetPred2 ConvexMeasureConeNs14 ConvexMeasureConeNs26)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (Loc convex_measure_prop_lem_938 IsPrimeLePred116 artinGaloisDef_50 convex_measure_iff_lem_274 convex_measure_eq_lem_6708)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (sum_eq_lem_32 zmod_eq_lem_1160 matrix_linear_eq_lem_716 convex_measure_eq_lem_5350 convex_measure_eq_lem_3042 convex_measure_eq_lem_858)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_prop_of_disjoint_lem_2 convex_measure_exists_lem_350 convexMeasureDef_424 convex_measure_eq_of_disjoint_lem_68 val_iff_lem_8 disjoint_eq_lem_36)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (convex_measure_prop_lem_1182)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

def IsZmodEqZeroPred6 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : PolynomialRingsNs232 p) : towerBound → ({d : ArtinGaloisStruct14 p // IsSuppSubsetPred2 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => sum_eq_lem_32 p ι d.1 ω

namespace ConvexMeasureNs524

private theorem matrix_linear_prop_lem_1984 {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) : ConvexMeasureConeNs26 I (IsMvpolyPolyIdealEqZeroPred12 W Z) :=
  ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6708 ⟨I, IsConvexMeasureExistsPred82⟩) IsConvexMeasureExistsPred82

theorem polynomial_rings_le_lem_14 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem matrix_linear_eq_of_disjoint_lem_2 [W.IsDense] {Γ : Type} {Z : towerBound → Γ} {I J : Finset CombinatoricsGraphNs16}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) (hd : Disjoint I J) :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z (IsPrimeLePred116 J)) ⊞₂ convexMeasureDef_424 W (I ∪ J) = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ convexMeasureDef_424 W I := by
  have h_eq_hyp_6846 := (convex_measure_iff_lem_274.2 le_rfl : DependsOn (IsPrimeLePred116 J) (J : Set CombinatoricsGraphNs16))
  rw [(convex_measure_eq_zero_lem_1022 (convex_measure_prop_of_disjoint_lem_2 IsConvexMeasureExistsPred82 h_eq_hyp_6846 hd)).1, convex_measure_eq_of_disjoint_lem_68 hd]
  exact FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1594 (disjoint_eq_lem_36 (W := W) (I ∪ J)).symm
    (matrix_linear_prop_lem_1984 (IsConvexMeasureExistsPred82.mono (Finset.coe_subset.2 Finset.subset_union_left))).polynomial_rings_prop_lem_2038.symm
    (matrix_linear_prop_lem_1984 (h_eq_hyp_6846.mono (Finset.coe_subset.2 Finset.subset_union_right))).polynomial_rings_prop_lem_2038.symm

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
    ConvexMeasureNs78 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [ConvexMeasureNs78, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem prime_disjoint_eq_lem (s t : Finset ℕ) : core_arithmetic_le_lem_6 p ι (s ∪ t) = core_arithmetic_le_lem_6 p ι s ∪ core_arithmetic_le_lem_6 p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem disjoint_zmod_eq_lem_2 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (core_arithmetic_le_lem_6 p ι s) (core_arithmetic_le_lem_6 p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem zmod_eq_lem_400 (d : ArtinGaloisStruct14 p) (ω : towerBound) :
    sum_eq_lem_32 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => artinGaloisDef_50 p (ι l) ω) d := rfl

theorem combinatorics_graph_iff_lem_426 {l : ℕ} {ω ω' : towerBound} :
    artinGaloisDef_50 p l ω = artinGaloisDef_50 p l ω' ↔ ω (val_iff_lem_8 p l) = ω' (val_iff_lem_8 p l) := by
  have hs : ConvexMeasureTypeclass.size (val_iff_lem_8 p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel polynomial_rings_le_lem_14
  unfold artinGaloisDef_50
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (val_iff_lem_8 p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (val_iff_lem_8 p l)).isLt hs), Fin.val_inj]

theorem matrix_linear_iff_lem_726 {s : Finset ℕ} {ω ω' : towerBound} :
    IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι s) ω = IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι s) ω' ↔ ∀ l ∈ s, artinGaloisDef_50 p (ι l) ω = artinGaloisDef_50 p (ι l) ω' := by
  refine ⟨fun h l hl => combinatorics_graph_iff_lem_426.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact combinatorics_graph_iff_lem_426.1 (h l hl)

variable {ι}

theorem matrix_linear_eq_of_supp_lem_12 {d : ArtinGaloisStruct14 p} {ω ω' : towerBound}
    (h : ∀ l ∈ d.support, artinGaloisDef_50 p (ι l) ω = artinGaloisDef_50 p (ι l) ω') : sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem matrix_linear_prop_of_supp_lem {d : ArtinGaloisStruct14 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (sum_eq_lem_32 p ι d) (core_arithmetic_le_lem_6 p ι s : Set CombinatoricsGraphNs16) := fun _ _ h' => matrix_linear_eq_of_supp_lem_12 fun _ hl =>
  combinatorics_graph_iff_lem_426.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem matrix_linear_eq_lem_1866 (d : ArtinGaloisStruct14 p) : Loc (sum_eq_lem_32 p ι d) := ⟨_, matrix_linear_prop_of_supp_lem (subset_refl _)⟩

theorem submodule_zmod_mem_lem_6 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) :
    DependsOn (forms ι (hyp s φ)) (core_arithmetic_le_lem_6 p ι s : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun d => matrix_linear_prop_of_supp_lem d.2.1 h

theorem matrix_linear_eq_of_submodule_zmod_lem_8 {S : Set (ArtinGaloisStruct14 p)} {ω ω' : towerBound} (h : ∀ d ∈ S, sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω')
    {d : ArtinGaloisStruct14 p} (hd : d ∈ Submodule.span (ZMod p) S) : sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω' := by
  rw [zmod_eq_lem_400, zmod_eq_lem_400]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← zmod_eq_lem_400, ← zmod_eq_lem_400]; exact h x hx) hd

theorem matrix_linear_eq_of_submodule_zmod_lem_16 {S : Set (ArtinGaloisStruct14 p)} {d : ArtinGaloisStruct14 p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : IsMvpolyPolyIdealEqZeroPred12 W (forms ι S) = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) :=
  convex_measure_eq_lem_5488 (fun _ _ hω => funext fun x => matrix_linear_eq_of_submodule_zmod_lem_8 (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem matrix_linear_exists_lem_12 {φ : PolynomialRingsNs232 p} {d : ArtinGaloisStruct14 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem matrix_linear_eq_lem_4710 {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp (s ∪ t) φ)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (forms ι (hyp s φ)) (IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι t))) := by
  apply convex_measure_eq_lem_5488
  · intro ω ω' hω
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω
    funext ⟨d, h_step_hyp_27646, h_deriv_hyp_22⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (h_step_hyp_27646 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, matrix_linear_exists_lem_12 fun l hl => h l (hd₂ hl), add_zero, h_deriv_hyp_22] at this
    show sum_eq_lem_32 p ι d ω = sum_eq_lem_32 p ι d ω'
    rw [← hsplit, congrFun (zmod_eq_lem_1160 ι _ _) ω, congrFun (zmod_eq_lem_1160 ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (matrix_linear_eq_of_supp_lem_12 fun l hl => (matrix_linear_iff_lem_726 ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, h_deriv_hyp_22⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, h_deriv_hyp_22⟩,
      (matrix_linear_iff_lem_726 ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [forms, matrix_linear_eq_lem_716] using this

theorem matrix_linear_eq_lem_9850 (g : convexMeasureDef_312) (s : Finset ℕ) (φ : PolynomialRingsNs232 p) :
    g • IsMatrixLinearIffPred128 W ι s φ = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g (forms ι (hyp s φ))) ⊞₂ g • convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι s) := by
  rw [IsMatrixLinearIffPred128, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g ⟨_, submodule_zmod_mem_lem_6 s φ⟩]

theorem matrix_linear_eq_of_supp_lem_22 {d : ArtinGaloisStruct14 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d)) := matrix_linear_prop_lem_1984 (matrix_linear_prop_of_supp_lem h)

theorem matrix_linear_eq_lem_8262 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) :
    ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp s φ))) := matrix_linear_prop_lem_1984 (submodule_zmod_mem_lem_6 s φ)

theorem matrix_linear_eq_lem_10510 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs26 I (convexMeasureDef_424 W I) :=
  convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)

theorem matrix_linear_eq_lem_8038 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs14 (convexMeasureDef_424 W I) := convex_measure_eq_lem_858 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩

theorem matrix_linear_eq_lem_12910 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι s) (IsMatrixLinearIffPred128 W ι s φ) := by
  intro g I' hg hdis
  rw [IsMatrixLinearIffPred128, convex_measure_eq_lem_3814, matrix_linear_eq_lem_8262 s φ g I' hg hdis, matrix_linear_eq_lem_10510 _ g I' hg hdis]

variable [W.IsDense]

theorem matrix_linear_eq_lem_6498 (s : Finset ℕ) (φ : PolynomialRingsNs232 p) : ConvexMeasureConeNs14 (IsMatrixLinearIffPred128 W ι s φ) := by
  set I := core_arithmetic_le_lem_6 p ι s
  have hI := (convex_measure_iff_lem_274.2 le_rfl : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16))
  simpa [IsMatrixLinearIffPred128] using (convex_measure_prop_lem_938 (disjoint_eq_lem_36 (W := W) I) ⟨convex_measure_eq_lem_3042 ⟨I, hI⟩, I, matrix_linear_prop_lem_1984 hI⟩
    ⟨matrix_linear_eq_lem_8038 I, I, matrix_linear_eq_lem_10510 I⟩ (convex_measure_eq_lem_3042 ⟨_, submodule_zmod_mem_lem_6 s φ⟩)
    (matrix_linear_eq_lem_8262 s φ).polynomial_rings_prop_lem_2038 1).2

theorem matrix_linear_eq_lem_3046 {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (hs : ConvexMeasureNs78 s φ) (ht : ConvexMeasureNs78 t φ) :
    IsMatrixLinearIffPred128 W ι s φ = IsMatrixLinearIffPred128 W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, ConvexMeasureNs78 s φ → IsMatrixLinearIffPred128 W ι (s ∪ t) φ = IsMatrixLinearIffPred128 W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, IsMatrixLinearIffPred128, IsMatrixLinearIffPred128,
      matrix_linear_eq_lem_4710 fun l hl => hs l (Finset.mem_sdiff.1 hl).2, prime_disjoint_eq_lem,
      matrix_linear_eq_of_disjoint_lem_2 (submodule_zmod_mem_lem_6 _ φ) (disjoint_zmod_eq_lem_2 ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end ConvexMeasureNs524

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
