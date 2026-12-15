module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticExistsPart3
public import Proofs.TensorLiouville.TensorLiouvilleNs2TensorLiouvilleLt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

abbrev TensorLiouvilleStruct36 (I : Finset matrixDef_658) : Type := {x : ConvexMeasureNs406 matrixDef_658 // CombinatoricsGraphNs406 I x}
abbrev TensorLiouvilleStruct48 (I : Finset matrixDef_658) : Type := {p : ConvexMeasureNs406 matrixDef_658 × ℝ // CombinatoricsGraphNs406 I p.1 ∧ 0 < combinatoricsGraphDef_620 I p.1}
abbrev IsCoreArithmeticExistsPred16 (I : Finset matrixDef_658) : Type := TensorLiouvilleStruct36 I ⊕ TensorLiouvilleStruct48 I

open Classical in
def coreArithmeticDef_2874 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : IsCoreArithmeticExistsPred16 I := .inl (if h : CombinatoricsGraphNs406 I x then ⟨x, h⟩ else ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, combinatorics_graph_lt_lem_304 I⟩)

open Classical in
def IsTensorLiouvilleLtPred4 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) (b : ℝ) : IsCoreArithmeticExistsPred16 I :=
  if h : CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x then .inr ⟨(x, b), h⟩ else coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20

variable {F F' : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658}

theorem tensor_liouville_lt_lem_10 (hx : CombinatoricsGraphNs406 I x) : coreArithmeticDef_2874 I x = .inl ⟨x, hx⟩ := by rw [coreArithmeticDef_2874, dite_eq_left hx]

theorem tensor_liouville_eq_lem_926 (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) (b : ℝ) : IsTensorLiouvilleLtPred4 I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev ArtinGaloisDegreeNs : Type := ℕ × ℕ × ℕ
abbrev tot_deg_ne_zero_lem_2 : Ultrafilter ArtinGaloisDegreeNs := abs_le_lem_10 polynomial_rings_prop_lem_16 (abs_le_lem_10 polynomial_rings_prop_lem_16 polynomial_rings_prop_lem_16)
abbrev ncard_abs_lt_of_card_lem : Ultrafilter (ℕ × ArtinGaloisDegreeNs) := abs_le_lem_10 polynomial_rings_prop_lem_16 tot_deg_ne_zero_lem_2

theorem tensor_liouville_eventually_lem_50 {p : ArtinGaloisDegreeNs → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (tot_deg_ne_zero_lem_2 : Filter ArtinGaloisDegreeNs), p σ :=
  tensor_liouville_iff_lem_48.2 ((h.filter_mono tensor_liouville_le_lem_106).mono fun _ hn => tensor_liouville_iff_lem_48.2 (hn.filter_mono tensor_liouville_le_lem_106))

theorem tensor_liouville_eventually_lem_30 {p : ℕ × ArtinGaloisDegreeNs → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)), p z :=
  tensor_liouville_iff_lem_48.2 (Eventually.of_forall fun m => tensor_liouville_eventually_lem_50 (h m))

theorem tendsto_eq_lem_346 : Tendsto (fun σ : ArtinGaloisDegreeNs => σ.2.2) tot_deg_ne_zero_lem_2 polynomial_rings_prop_lem_16 :=
  (tendsto_prop_lem_6 polynomial_rings_prop_lem_16 polynomial_rings_prop_lem_16).comp (tendsto_prop_lem_6 polynomial_rings_prop_lem_16 (abs_le_lem_10 polynomial_rings_prop_lem_16 polynomial_rings_prop_lem_16))

theorem tendsto_eq_lem_412 : Tendsto (fun z : ℕ × ArtinGaloisDegreeNs => z.2.2.2) ncard_abs_lt_of_card_lem polynomial_rings_prop_lem_16 :=
  tendsto_eq_lem_346.comp (tendsto_prop_lem_6 polynomial_rings_prop_lem_16 tot_deg_ne_zero_lem_2)

theorem tendsto_eq_lem_256 : Tendsto (fun σ : ArtinGaloisDegreeNs => σ.2.2) tot_deg_ne_zero_lem_2 atTop := tendsto_eq_lem_346.mono_right tensor_liouville_le_lem_106

theorem tendsto_eventually_lem_38 : Tendsto (fun z : ℕ × ArtinGaloisDegreeNs => z.2.2.2) ncard_abs_lt_of_card_lem atTop :=
  tendsto_eq_lem_412.mono_right tensor_liouville_le_lem_106

theorem tensor_liouville_eventually_lem_2 (I : Finset matrixDef_658) : ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)), #I ≤ z.2.2.2 :=
  tendsto_eventually_lem_38.eventually (eventually_ge_atTop #I)

theorem tensor_liouville_mem_lem_40 (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def IsAbsEqPred8 (F : Flat) (I : Finset matrixDef_658) (p : TensorLiouvilleStruct48 I) (σ : ArtinGaloisDegreeNs) : TensorLiouvilleTellNs (CMFieldProperties I σ.2.2) :=
  tensorLiouvilleDef_134 F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def lin_indep_exists_lem (F : Flat) (I : Finset matrixDef_658) : IsCoreArithmeticExistsPred16 I → ∀ z : ℕ × ArtinGaloisDegreeNs, TensorLiouvilleTellNs (CMFieldProperties I z.2.2.2)
  | .inl y, z => tensorLiouvilleDef_174 I z.2.2.2 y
  | .inr p, z => matrixDef_808 (IsAbsEqPred8 F I) p z

def tensorLiouvilleDef_114 (F : Flat) (I : Finset matrixDef_658) (c : IsCoreArithmeticExistsPred16 I) (z : ℕ × ArtinGaloisDegreeNs) : TensorLiouvilleTellNs (CMFieldProperties I z.2.2.2) := (lin_indep_exists_lem F I c z).matrix_lt_lem

theorem tensor_liouville_eq_lem_262 (hx : CombinatoricsGraphNs406 I x) (z : ℕ × ArtinGaloisDegreeNs) : lin_indep_exists_lem F I (coreArithmeticDef_2874 I x) z = tensorLiouvilleDef_174 I z.2.2.2 x := by
  rw [tensor_liouville_lt_lem_10 hx, lin_indep_exists_lem]

theorem tensor_liouville_eq_lem_326 (hx : CombinatoricsGraphNs406 I x) (z : ℕ × ArtinGaloisDegreeNs) : (tensorLiouvilleDef_114 F I (coreArithmeticDef_2874 I x) z).Eqv (tensorLiouvilleDef_174 I z.2.2.2 x) := by
  rw [tensorLiouvilleDef_114, tensor_liouville_eq_lem_262 hx]
  exact tensor_liouville_eq_lem_604

theorem tensor_liouville_eq_lem_964 (z : ℕ × ArtinGaloisDegreeNs) : (lin_indep_exists_lem F I (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) z).WittSubspaceSystemNs := by
  rw [tensor_liouville_eq_lem_262 (combinatorics_graph_lt_lem_304 I)]
  exact abs_eq_lem_546

theorem tensor_liouville_eq_lem_54 (z : ℕ × ArtinGaloisDegreeNs) : (tensorLiouvilleDef_114 F I (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) z).WittSubspaceSystemNs := tensor_liouville_lt_lem_8 (tensor_liouville_eq_lem_964 z)

theorem tensor_liouville_eq_lem_574 (c : IsCoreArithmeticExistsPred16 I) (z : ℕ × ArtinGaloisDegreeNs) : (tensorLiouvilleDef_114 F I c z).matrix_lt_lem = lin_indep_exists_lem F I c z := tensor_liouville_eq_lem_16 _

theorem abs_eq_lem_784 : ConvexMeasureNs784 (tot_deg_ne_zero_lem_2 : Filter ArtinGaloisDegreeNs) (IsAbsEqPred8 F I) := fun p =>
  ⟨3, tensor_liouville_eventually_lem_50 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((core_arithmetic_eventually_lem_90 (tensor_liouville_mem_lem_40 n).1.le Ξ).filter_mono tensor_liouville_le_lem_106).mono fun _ hj =>
      hj.trans (by linarith [(tensor_liouville_mem_lem_40 n).2]))⟩

theorem tensor_liouville_prop_of_abs_lem_4 : CombinatoricsGraphNs74 (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)) (lin_indep_exists_lem F I)
  | .inl y => (tendsto_eq_lem_620 I y).comp tendsto_eventually_lem_38
  | .inr p => abs_eq_lem_784.convex_measure_prop_lem_1778 p

theorem tensor_liouville_eventually_lem_60 : CombinatoricsGraphNs74 (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)) (tensorLiouvilleDef_114 F I) := fun c => by
  simpa only [tensorLiouvilleDef_114, TensorLiouvilleTellNs.euclid_norm_eq_lem_6] using tensor_liouville_prop_of_abs_lem_4 c

theorem tensor_liouville_eventually_lem_32 (hF : F.WittSubspaceNs908) (p : TensorLiouvilleStruct48 I) :
    ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)), (lin_indep_exists_lem F I (.inr p) z).wittSubspaceDef_534 F ≤ 0 :=
  (tensor_liouville_eventually_lem_2 I).mono fun z hz => (core_arithmetic_eq_zero_lem_158 hF (tensor_liouville_mem_lem_40 z.1).1.le _ hz).le

theorem tensor_liouville_eventually_lem_54 (hF : F.WittSubspaceNs908) (k : IsCoreArithmeticExistsPred16 I) : ∃ y, CombinatoricsGraphNs406 I y ∧ ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)),
    ∀ u, (mvpoly_poly_eq_lem_28 1 (lin_indep_exists_lem F I k z) u).ex F 1 ≤ (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_174 I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, combinatorics_graph_lt_lem_304 I, (tensor_liouville_eventually_lem_32 hF p).mono fun z hz u => (tensor_liouville_le_lem_178 one_pos hz u).trans ?_⟩
    exact (tensor_liouville_eq_lem_238 one_pos abs_eq_lem_546 (tensor_liouville_eq_lem_746 u)).ge

theorem tensor_liouville_eventually_lem_14 (hm : CombinatoricsGraphNs60 F F') (hF : F.WittSubspaceNs908) (hF' : F'.WittSubspaceNs908) (c k : IsCoreArithmeticExistsPred16 I) :
    ∃ B : ℝ, ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)), (mvpoly_poly_eq_lem_28 1 (lin_indep_exists_lem F I k z) (tensorLiouvilleDef_114 F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := tensor_liouville_eventually_lem_54 hF k
  obtain ⟨x, hx, hc⟩ := tensor_liouville_eventually_lem_54 hF' c
  obtain ⟨B, hB⟩ := core_arithmetic_eventually_lem_12 F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_eventually_lem_38.eventually hB] with z hk hc hB
  calc (mvpoly_poly_eq_lem_28 1 (lin_indep_exists_lem F I k z) (tensorLiouvilleDef_114 F' I c z)).ex F 1
      ≤ (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_174 I z.2.2.2 y) (lin_indep_exists_lem F' I c z).matrix_lt_lem).ex F 1 := hk _
    _ = (mvpoly_poly_eq_lem_28 1 (lin_indep_exists_lem F' I c z) (tensorLiouvilleDef_174 I z.2.2.2 y).matrix_lt_lem).ex F' 1 := matrix_le_lem_156 hm _ _
    _ ≤ (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_174 I z.2.2.2 x) (tensorLiouvilleDef_174 I z.2.2.2 y).matrix_lt_lem).ex F' 1 := hc _
    _ = (mvpoly_poly_eq_lem_28 1 (tensorLiouvilleDef_174 I z.2.2.2 x) (tensorLiouvilleDef_174 I z.2.2.2 y)).ex F' 1 := tensor_liouville_eq_lem_238 one_pos (tensor_liouville_eq_lem_746 _) tensor_liouville_eq_lem_604
    _ ≤ B := hB

abbrev CoreArithmeticNs584 (F F' : Flat) (I : Finset matrixDef_658) (r : PolynomialRingsNs2058 (IsCoreArithmeticExistsPred16 I) (IsCoreArithmeticExistsPred16 I)) : Prop :=
  TensorLiouvilleNs54 F (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)) 1 (tensorLiouvilleDef_114 F' I) (lin_indep_exists_lem F I) r

theorem tensor_liouville_exists_lem_108 (hm : CombinatoricsGraphNs60 F F') (hF : F.WittSubspaceNs908) (hF' : F'.WittSubspaceNs908) (I : Finset matrixDef_658) :
    ∃ r, CoreArithmeticNs584 F F' I r ∧ r.HasHasseSchmidtDerivationKernel :=
  tensor_liouville_prop_lem_150 F ncard_abs_lt_of_card_lem one_pos _ _ tensor_liouville_eventually_lem_60 tensor_liouville_prop_of_abs_lem_4 (tensor_liouville_eventually_lem_14 hm hF hF')

theorem CoreArithmeticNs584.matrix_lt_lem (hm : CombinatoricsGraphNs60 F F') {r : PolynomialRingsNs2058 (IsCoreArithmeticExistsPred16 I) (IsCoreArithmeticExistsPred16 I)} (h : CoreArithmeticNs584 F F' I r) :
    CoreArithmeticNs584 F' F I r.matrix_lt_lem := by
  have h' : TensorLiouvilleNs54 F' (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)) 1 (tensorLiouvilleDef_114 F I) (fun c z => (tensorLiouvilleDef_114 F' I c z).matrix_lt_lem) r.matrix_lt_lem :=
    TensorLiouvilleNs54.matrix_lt_lem hm @h
  rwa [funext₂ tensor_liouville_eq_lem_574] at h'

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
