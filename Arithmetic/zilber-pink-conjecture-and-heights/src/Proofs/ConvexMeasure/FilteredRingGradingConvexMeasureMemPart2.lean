module

public import Proofs.ConvexMeasure.FlatIntegrableEq88
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading
open CoreArithmeticNs3666
namespace Flat
variable {L : Type*} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : FilteredRingGrading L} {A B : Set Ω} {S T : L}

theorem PolynomialRingsNs1928.convex_measure_mem_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 A T) : S = T := by
  have h := congrArg (fun w : FilteredRingGrading L => w.step 1) (Flat.convex_measure_mem_lem_14 hS.rep hT.rep)
  simpa only [convex_measure_lt_lem_182 _ one_pos le_rfl] using h

theorem PolynomialRingsNs1928.congr (hS : Φ.PolynomialRingsNs1928 A S) (h : A = B) : Φ.PolynomialRingsNs1928 B S := h ▸ hS

theorem matrix_linear_eq_lem_3368 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : ConvexMeasureShiftNs x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.convex_measure_mem_lem_14 h (Flat.mvpoly_poly_eq_lem_20 Φ)

theorem polynomial_rings_prop_lem_2038 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : WittSubspacePointsNs4 x y z := by
  rw [(matrix_linear_eq_lem_3368 hx hy).polynomial_rings_iff_lem_330, Φ.integral_eq_lem_164 hz hx, Φ.integral_eq_lem_164 hz hy]
  simp [integral_neg]

theorem convex_measure_eq_lem_6374 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : ConvexMeasureShiftNs x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.measurable_exp_eq_of_cont_lem_2 hx).neg (Φ.memLp hx).neg
  rw [(matrix_linear_eq_lem_3368 hx hy').convex_measure_lt_lem_90 h (polynomial_rings_prop_lem_2038 hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem convex_measure_eq_lem_6810 (Φ : Flat L ν) : Φ.PolynomialRingsNs1928 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := convex_measure_exists_of_measurable_lem_2 Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 := ConvexMeasureNs2062.strict (bot_lt_iff_ne_bot.2 coeff_ne_zero_of_val_lem)
    rw [hS.matrix_linear_eq_lem_226, CoreArithmeticExtendNs4.val_bot] at core_arithmetic_eq_lem_15176
    simp at core_arithmetic_eq_lem_15176
  exact e ▸ hS

theorem convex_measure_eq_lem_4086 (Φ : Flat L ν) : Φ.PolynomialRingsNs1928 univ ⊤ := by
  obtain ⟨S, hS⟩ := convex_measure_exists_of_measurable_lem_2 Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_15176 := ConvexMeasureNs2062.strict (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
    rw [hS.matrix_linear_eq_lem_226, integral_eq_lem_272 Φ] at core_arithmetic_eq_lem_15176
    exact lt_irrefl (mass_2 L) core_arithmetic_eq_lem_15176
  exact e ▸ hS

theorem PolynomialRingsNs1928.convex_measure_mem_lem {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.PolynomialRingsNs1928 (E j) (U j)) : Φ.PolynomialRingsNs1928 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_6810 Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).abs_eq_lem_14 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PolynomialRingsNs1928.convex_measure_prop_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.convex_measure_prop_lem_8 hT).congr (inter_compl_self A)).convex_measure_mem_lem_14 (convex_measure_eq_lem_6810 Φ))
    (((hS.abs_eq_lem_14 hT).congr (union_compl_self A)).convex_measure_mem_lem_14 (convex_measure_eq_lem_4086 Φ))

theorem PolynomialRingsNs1928.split {U : L} (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 Aᶜ T) (hU : Φ.PolynomialRingsNs1928 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.convex_measure_prop_lem_8 hS).abs_eq_lem_14 (hU.convex_measure_prop_lem_8 hT)).congr (inter_union_compl B A)).convex_measure_mem_lem_14 hU).symm

theorem convex_measure_eq_of_measurable_lem_26 (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.PolynomialRingsNs1928 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← FilteredRingGrading.ext (funext fun a => (convex_measure_eq_lem_2988 hy a).convex_measure_mem_lem_14 (h a))]
  exact hy

theorem convex_measure_eq_lem_126 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.convex_measure_eq_lem_126 c) := by
  refine convex_measure_eq_of_measurable_lem_26 ((Φ.measurable_exp_eq_of_cont_lem_2 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [convex_measure_eq_zero_lem_412]
  refine (convex_measure_eq_lem_2988 hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem ConvexMeasureNs1104.MeasurableStruct2 {L : Type*} [CoreArithmeticExtendNs4 L] {J : Type} [Fintype J] {x x' : J → FilteredRingGrading L}
    (h : ConvexMeasureNs1104 x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : ConvexMeasureNs1104 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.matrix_linear_eq_lem_3368 j, (h.matrix_linear_eq_lem_3368 j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.polynomial_rings_prop_lem_2038 i k
    · exact (h.polynomial_rings_prop_lem_2038 i k).symm
    · exact ⟨(h.polynomial_rings_prop_lem_2038 i k).1.symm, (h.polynomial_rings_prop_lem_2038 i k).2.symm⟩
    · exact ⟨(h.polynomial_rings_prop_lem_2038 i k).2.symm, (h.polynomial_rings_prop_lem_2038 i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.convex_measure_exists_lem_52
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.convex_measure_eq_lem_6374 (hΦ (.inl j)) (hΦ (.inr j)) (h.matrix_linear_eq_lem_3368 j)⟩⟩

end PlacedTensorLiouville.FilteredRingGrading
