module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280Part2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} (G : MatrixLinearNs1280 M ι)

theorem convex_measure_iff_lem_260 (s s' : Set ι) (v : M.toCoreArithmeticNs170.W) : (G.card_abs_prod_le_lem s).1 ((G.card_abs_prod_le_lem s').1 v) = (G.card_abs_prod_le_lem (s ∩ s')).1 v := by
  rw [← G.matrix_linear_lt_lem_34]; rfl

theorem convex_measure_iff_lem_6 {s : Set ι} {v : M.toCoreArithmeticNs170.W} :
    (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1 ↔ (G.card_abs_prod_le_lem s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.card_abs_prod_le_lem s).1 (x ()) = v := congrFun hx ()
  rw [convex_measure_iff_lem_260, Set.inter_self]

theorem convex_measure_eq_zero_lem_906 (s : Set ι) (v : M.toCoreArithmeticNs170.W) : (fun _ : Unit => (G.card_abs_prod_le_lem s).1 v) ∈ (G.core_arithmetic_prop_lem_12 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem matrix_linear_eq_zero_lem_1066 : G.card_abs_prod_le_lem ∅ = 0 := by
  simp [MatrixLinearNs1280.card_abs_prod_le_lem]

theorem convex_measure_mem_lem_484 {s : Set ι} {v : M.toCoreArithmeticNs170.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1 := by
  have h0 : (G.card_abs_prod_le_lem sᶜ).1 v = 0 := by
    simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (convex_measure_iff_lem_6 G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.matrix_linear_lt_of_disjoint_lem disjoint_compl_right, Set.union_compl_self, G.disjoint_eq_lem_24] :
      G.card_abs_prod_le_lem s + G.card_abs_prod_le_lem sᶜ = 1)) v

theorem convex_measure_mem_lem_112 {s s' : Set ι} {f : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.toCoreArithmeticNs170.W}
    (core_arithmetic_eq_lem_15176 : (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1) : (fun _ : Unit => f.1 v) ∈ (G.core_arithmetic_prop_lem_12 s').1 := by
  refine G.matrix_linear_le_lem_1798 (fun i hi => ?_) ⟨fun _ => v, core_arithmetic_eq_lem_15176, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.supp_eq_lem_60]; exact (convex_measure_iff_lem_6 G (v := x ())).1 hx
  refine convex_measure_mem_lem_484 G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem abs_sum_mem_of_supp_lem {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.card_abs_prod_le_lem {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem convex_measure_eq_zero_of_supp_lem_12 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.card_abs_prod_le_lem s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
