module

public import Proofs.ConvexMeasure.FlatFinrankAbsZmod
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading
open CoreArithmeticNs3666
namespace Flat
variable {L : Type*} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : FilteredRingGrading L} {A B : Set Ω} {S T : L}

theorem PolynomialRingsNs1928.convex_measure_mem_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem PolynomialRingsNs1928.congr (hS : Φ.PolynomialRingsNs1928 A S) (h : A = B) : Φ.PolynomialRingsNs1928 B S := h ▸ hS

theorem matrix_linear_eq_lem_3368 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : ConvexMeasureShiftNs x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact convex_measure_mem_lem_14 this Φ.mvpoly_poly_eq_lem_20

theorem polynomial_rings_prop_lem_2038 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : WittSubspacePointsNs4 x y z := by
  rw [(matrix_linear_eq_lem_3368 hx hy).polynomial_rings_iff_lem_330, Φ.integral_eq_lem_164 hz hx, Φ.integral_eq_lem_164 hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem convex_measure_eq_lem_6374 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : ConvexMeasureShiftNs x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurable_exp_eq_of_cont_lem_2 hx).neg (Φ.memLp hx).neg
  rwa [(matrix_linear_eq_lem_3368 hx hu).convex_measure_lt_lem_90 h (polynomial_rings_prop_lem_2038 hx hu hy)]

variable [IsFiniteMeasure ν]
theorem convex_measure_eq_lem_6810 (Φ : Flat L ν) : Φ.PolynomialRingsNs1928 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.convex_measure_exists_of_measurable_lem_2 .empty
  rwa [← CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (a := S) (by rw [hS.matrix_linear_eq_lem_226, measureReal_empty])]

theorem convex_measure_eq_lem_4086 (Φ : Flat L ν) : Φ.PolynomialRingsNs1928 univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.convex_measure_exists_of_measurable_lem_2 .univ
  rwa [← CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (a := S) (by rw [hS.matrix_linear_eq_lem_226, Φ.integral_eq_lem_272])]

theorem PolynomialRingsNs1928.convex_measure_mem_lem {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.PolynomialRingsNs1928 (E j) (U j)) :
    Φ.PolynomialRingsNs1928 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.convex_measure_eq_lem_6810
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).abs_eq_lem_14 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PolynomialRingsNs1928.convex_measure_prop_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.convex_measure_prop_lem_8 hT).congr (inter_compl_self A)).convex_measure_mem_lem_14 Φ.convex_measure_eq_lem_6810),
    codisjoint_iff.2 (((hS.abs_eq_lem_14 hT).congr (union_compl_self A)).convex_measure_mem_lem_14 Φ.convex_measure_eq_lem_4086)⟩

theorem PolynomialRingsNs1928.split {U : L} (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 Aᶜ T) (hU : Φ.PolynomialRingsNs1928 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.convex_measure_mem_lem_14 (((hU.convex_measure_prop_lem_8 hS).abs_eq_lem_14 (hU.convex_measure_prop_lem_8 hT)).congr (inter_union_compl B A))

theorem convex_measure_eq_of_measurable_lem_26 (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.PolynomialRingsNs1928 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from FilteredRingGrading.ext (funext fun a => (h a).convex_measure_mem_lem_14 (convex_measure_eq_lem_2988 hu a))]

theorem convex_measure_eq_lem_126 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.convex_measure_eq_lem_126 c) :=
  convex_measure_eq_of_measurable_lem_26 ((Φ.measurable_exp_eq_of_cont_lem_2 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (convex_measure_eq_lem_2988 hx (a - c)).congr (by ext ω; simp)
end Flat

theorem ConvexMeasureNs1104.MeasurableStruct2 {L : Type*} [CoreArithmeticExtendNs4 L] {J : Type} [Fintype J] {x x' : J → FilteredRingGrading L} (h : ConvexMeasureNs1104 x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : ConvexMeasureNs1104 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.matrix_linear_eq_lem_3368 j
      | inr j => exact (h.matrix_linear_eq_lem_3368 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.polynomial_rings_prop_lem_2038 i j, (h.polynomial_rings_prop_lem_2038 i j).symm, (h.polynomial_rings_prop_lem_2038 i j).imp WittSubspacePointsNs4.symm WittSubspacePointsNs4.symm,
        (h.polynomial_rings_prop_lem_2038 i j).symm.imp WittSubspacePointsNs4.symm WittSubspacePointsNs4.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.convex_measure_exists_lem_52
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.convex_measure_eq_lem_6374 (rep (.inl j)) (rep (.inr j)) (h.matrix_linear_eq_lem_3368 j)⟩⟩

end PlacedTensorLiouville.FilteredRingGrading
