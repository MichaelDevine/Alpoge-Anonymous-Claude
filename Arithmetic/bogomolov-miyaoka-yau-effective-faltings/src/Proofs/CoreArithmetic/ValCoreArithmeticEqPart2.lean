import Proofs.CoreArithmetic.CoreArithmeticUnitPart46
import Proofs.CoreArithmetic.CoreArithmeticNs2666SumEqZero

noncomputable section

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662 CoreArithmeticNs2666
open scoped Classical

theorem core_arithmetic_eq_lem_21094 : IsArtinGaloisEqPred1186 := by
  intro hC hO
  unfold IsSumEqZeroPred16 IsArtinGaloisPropPred94
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨matrix_linear_mem_lem_1702, -, -, hfin, h_step_hyp_30152⟩ := hO k K X s b hb
  let F : k → Finset (Place k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ abs_le_lem_6 X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), X.tensor_liouville_le_lem_2 y f) =
      ∑ P ∈ F c, X.tensor_liouville_le_lem_2 P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.tensor_liouville_le_lem_2 y f) (hfin c)
  have h_step_hyp_5064 : ∀ i, matrixLinearDef_666 X (b i) η = ∑ P ∈ F (b i), X.tensor_liouville_le_lem_2 P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((h_step_hyp_30152 P).2 _ hi).2.1).symm.trans ((h_step_hyp_30152 P).2 _ hj).2.1))
  let U : Finset (Place k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.tensor_liouville_le_lem_2 P f = ∑ i, ∑ P ∈ F (b i), X.tensor_liouville_le_lem_2 P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have h_step_hyp_56656 : ∀ P, P ∉ U → ∀ i, P ∉ abs_le_lem_6 X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := sum_eq_zero_lem_108 hC X η U fun P hP => core_arithmetic_eq_zero_lem_50 X b hC hO hb hη P (h_step_hyp_56656 P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => h_step_hyp_5064 i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((h_step_hyp_30152 P).2 _ h2).2.1).symm.trans ((h_step_hyp_30152 P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := sum_eq_zero_lem_108 hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact core_arithmetic_eq_zero_lem_546 X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (h_step_hyp_56656 P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.tensor_liouville_le_lem_2 P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => core_arithmetic_eq_lem_21850 X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.tensor_liouville_le_lem_2 P (η / (X.x - algebraMap k K c)) =
        matrixLinearDef_666 X (b i) η / (b i - c) := by
      intro i
      rw [h_step_hyp_5064 i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        core_arithmetic_eq_lem_19544 X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have core_arithmetic_eq_lem_15176 : (∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : Place k K => y.val η) (hfin c)
    have hneg : ∀ i, matrixLinearDef_666 X (b i) η / (c - b i) = -(matrixLinearDef_666 X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [core_arithmetic_eq_lem_15176, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end Arithmetic2.Parshin.Val
