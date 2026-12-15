module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} (G : MatrixLinearNs1280 M ι)

theorem convex_measure_iff_lem_260 (s s' : Set ι) (v : M.toCoreArithmeticNs170.W) : (G.card_abs_prod_le_lem s).1 ((G.card_abs_prod_le_lem s').1 v) = (G.card_abs_prod_le_lem (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.matrix_linear_lt_lem_34 s s')) v

theorem convex_measure_iff_lem_6 {s : Set ι} {v : M.toCoreArithmeticNs170.W} : (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1 ↔ (G.card_abs_prod_le_lem s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.card_abs_prod_le_lem s).1 (u ()) = v := congrFun e ()
  rw [← e, convex_measure_iff_lem_260, Set.inter_self]

theorem convex_measure_eq_zero_lem_906 (s : Set ι) (v : M.toCoreArithmeticNs170.W) : (fun _ : Unit => (G.card_abs_prod_le_lem s).1 v) ∈ (G.core_arithmetic_prop_lem_12 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem matrix_linear_eq_zero_lem_1066 : G.card_abs_prod_le_lem ∅ = 0 := by simp [MatrixLinearNs1280.card_abs_prod_le_lem]

theorem convex_measure_mem_lem_484 {s : Set ι} {v : M.toCoreArithmeticNs170.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1 := by
  have split : G.card_abs_prod_le_lem s + G.card_abs_prod_le_lem sᶜ = 1 := by rw [← G.matrix_linear_lt_of_disjoint_lem disjoint_compl_right, Set.union_compl_self, G.disjoint_eq_lem_24]
  have off : (G.card_abs_prod_le_lem sᶜ).1 v = 0 := by
    rw [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.card_abs_prod_le_lem s).1 v + (G.card_abs_prod_le_lem sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← convex_measure_iff_lem_6] at sum

theorem convex_measure_mem_lem_112 {s s' : Set ι} {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toCoreArithmeticNs170.W} (core_arithmetic_eq_lem_15176 : (fun _ : Unit => v) ∈ (G.core_arithmetic_prop_lem_12 s).1) : (fun _ : Unit => f.1 v) ∈ (G.core_arithmetic_prop_lem_12 s').1 := by
  refine G.matrix_linear_le_lem_1798 (f := f) (fun i hi => ?_) ⟨_, core_arithmetic_eq_lem_15176, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine convex_measure_mem_lem_484 G (v := f.1 ((G.card_abs_prod_le_lem {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.supp_eq_lem_60]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem abs_sum_mem_of_supp_lem {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.card_abs_prod_le_lem {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem convex_measure_eq_zero_of_supp_lem_12 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.card_abs_prod_le_lem s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
