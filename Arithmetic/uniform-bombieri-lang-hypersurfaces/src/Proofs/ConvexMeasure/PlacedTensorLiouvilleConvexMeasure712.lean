module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def convexMeasureDef_712 (x : FilteredRingGrading L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem convex_measure_eq_lem_5252 (x : FilteredRingGrading L) : x.convexMeasureDef_712 ⊥ = ⊤ := rfl
@[simp] theorem convex_measure_eq_lem_5790 (x : FilteredRingGrading L) (a : ℝ) : x.convexMeasureDef_712 a = x.step a := rfl
theorem abs_eq_lem_798 (x : FilteredRingGrading L) : Antitone x.convexMeasureDef_712 := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def convex_measure_eq_lem_4730 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem convex_measure_eq_lem_6688 : convex_measure_eq_lem_4730 ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem convex_measure_eq_lem_6424 (a : ℝ) : convex_measure_eq_lem_4730 a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem convex_measure_eq_lem_4976 (a b : WithBot ℝ) : convex_measure_eq_lem_4730 (max a b) = convex_measure_eq_lem_4730 a ∩ convex_measure_eq_lem_4730 b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_lt_lem_4 (a : WithBot ℝ) : MeasurableSet (convex_measure_eq_lem_4730 a) := by
  induction a <;> simp

abbrev IsCoreArithmeticExistsPred8 := WithBot ℝ × WithBot ℝ
def convexMeasureDef_116 (p : IsCoreArithmeticExistsPred8) : Set (ℝ × ℝ) := convex_measure_eq_lem_4730 p.1 ×ˢ convex_measure_eq_lem_4730 p.2
def IsMatrixCoeffMatrixEqZeroPred (x y : FilteredRingGrading L) (p : IsCoreArithmeticExistsPred8) : L := x.convexMeasureDef_712 p.1 ⊓ y.convexMeasureDef_712 p.2

theorem measurable_eq_lem_110 (p : IsCoreArithmeticExistsPred8) : MeasurableSet (convexMeasureDef_116 p) := (measurable_lt_lem_4 _).prod (measurable_lt_lem_4 _)
theorem convex_measure_eq_lem_5862 (p q : IsCoreArithmeticExistsPred8) : convexMeasureDef_116 (p ⊔ q) = convexMeasureDef_116 p ∩ convexMeasureDef_116 q := by
  rw [convexMeasureDef_116, convexMeasureDef_116, convexMeasureDef_116, prod_inter_prod, ← convex_measure_eq_lem_4976, ← convex_measure_eq_lem_4976]; rfl
theorem convex_measure_eq_lem_2428 (x y : FilteredRingGrading L) (p : IsCoreArithmeticExistsPred8) : (complex_analytic_eq_lem_698 x y).real (convexMeasureDef_116 p) = val (IsMatrixCoeffMatrixEqZeroPred x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [convexMeasureDef_116, IsMatrixCoeffMatrixEqZeroPred, convex_measure_eq_lem_6688, convex_measure_eq_lem_6424, convex_measure_eq_lem_5252, convex_measure_eq_lem_5790, inf_top_eq,
    top_inf_eq, tendsto_eq_lem_66, convex_measure_eq_lem_1912, measurable_eq_lem_130]
  rw [univ_prod_univ, measurable_eq_lem_174, mass_2]

theorem convex_measure_eq_lem_3728 (x y : FilteredRingGrading L) (s t : Finset IsCoreArithmeticExistsPred8) :
    s.sup (IsMatrixCoeffMatrixEqZeroPred x y) ⊓ t.sup (IsMatrixCoeffMatrixEqZeroPred x y) = (s ×ˢ t).sup fun q => IsMatrixCoeffMatrixEqZeroPred x y (q.1 ⊔ q.2) :=
  convex_measure_eq_lem_4058 x.abs_eq_lem_798 y.abs_eq_lem_798 s t

theorem convex_measure_mem_lem_108 (x y : FilteredRingGrading L) {J : Type*} (s : Finset J) (p : J → IsCoreArithmeticExistsPred8) :
    val (s.sup fun j => IsMatrixCoeffMatrixEqZeroPred x y (p j)) = (complex_analytic_eq_lem_698 x y).real (⋃ j ∈ s, convexMeasureDef_116 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CoreArithmeticExtendNs4.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => IsMatrixCoeffMatrixEqZeroPred x y (p i)) ⊓ IsMatrixCoeffMatrixEqZeroPred x y (p j) = s.sup fun i => IsMatrixCoeffMatrixEqZeroPred x y (p i ⊔ p j) := by
      have := convex_measure_eq_lem_3728 x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, convexMeasureDef_116 (p i)) ∩ convexMeasureDef_116 (p j) = ⋃ i ∈ s, convexMeasureDef_116 (p i ⊔ p j) := by
      simp only [convex_measure_eq_lem_5862, iUnion_inter]
    have h₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (s.sup fun i => IsMatrixCoeffMatrixEqZeroPred x y (p i)) (IsMatrixCoeffMatrixEqZeroPred x y (p j))
    have h₂ := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := ⋃ i ∈ s, convexMeasureDef_116 (p i)) (measurable_eq_lem_110 (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← convex_measure_eq_lem_2428] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def WittSubspaceNs8 (x y : FilteredRingGrading L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset IsCoreArithmeticExistsPred8, U = s.sup (IsMatrixCoeffMatrixEqZeroPred x y) ∧ A = ⋃ p ∈ s, convexMeasureDef_116 p

namespace WittSubspaceNs8
variable {x y : FilteredRingGrading L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem IsWittSubspaceLePred2 : WittSubspaceNs8 x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem convex_measure_eq_lem_5710 (p : IsCoreArithmeticExistsPred8) : WittSubspaceNs8 x y (IsMatrixCoeffMatrixEqZeroPred x y p) (convexMeasureDef_116 p) := ⟨{p}, by simp, by simp⟩
theorem top : WittSubspaceNs8 x y ⊤ univ := by simpa [IsMatrixCoeffMatrixEqZeroPred, convexMeasureDef_116] using convex_measure_eq_lem_5710 (x := x) (y := y) (⊥, ⊥)
theorem abs_eq_lem_14 (h : WittSubspaceNs8 x y U A) (h' : WittSubspaceNs8 x y V B) : WittSubspaceNs8 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem convex_measure_prop_lem_8 (h : WittSubspaceNs8 x y U A) (h' : WittSubspaceNs8 x y V B) : WittSubspaceNs8 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [convex_measure_eq_lem_3728, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [convex_measure_eq_lem_5862, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem matrix_linear_eq_lem_226 (h : WittSubspaceNs8 x y U A) : val U = (complex_analytic_eq_lem_698 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact convex_measure_mem_lem_108 x y s id
theorem measurable_eq_lem (h : WittSubspaceNs8 x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_eq_lem_110 p
theorem convex_measure_mem_lem_12 (h : WittSubspaceNs8 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : FilteredRingGrading L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.convexMeasureDef_712 a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end WittSubspaceNs8

end FilteredRingGrading
end PlacedTensorLiouville
