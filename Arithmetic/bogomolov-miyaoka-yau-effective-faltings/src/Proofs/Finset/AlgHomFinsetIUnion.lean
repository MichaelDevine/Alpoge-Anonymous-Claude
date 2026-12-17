import Proofs.General.AuxModule69
import Proofs.Derivation.DerivationAlgHomFinsetEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291 DerivationAlgHomNs6
open scoped Classical

theorem aux_lem_27247 : auxDef_7715 := by
  intro hC hO
  unfold algHomSumDef auxDef_7365
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨aux_sym_6778, -, -, hfin, h_step_26621⟩ := hO k K X s b hb
  let F : k → Finset (aux_sym_9762 k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ aux_sym_124 X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), X.aux_sym_81 y f) =
      ∑ P ∈ F c, X.aux_sym_81 P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.aux_sym_81 y f) (hfin c)
  have h_step_4462 : ∀ i, aux_sym_4713 X (b i) η = ∑ P ∈ F (b i), X.aux_sym_81 P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((h_step_26621 P).2 _ hi).2.1).symm.trans ((h_step_26621 P).2 _ hj).2.1))
  let U : Finset (aux_sym_9762 k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.aux_sym_81 P f = ∑ i, ∑ P ∈ F (b i), X.aux_sym_81 P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have h_step_50168 : ∀ P, P ∉ U → ∀ i, P ∉ aux_sym_124 X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := sum_eq_zero_of_finset_lem_4 hC X η U fun P hP => aux_eq_zero_lem_88 X b hC hO hb hη P (h_step_50168 P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => h_step_4462 i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((h_step_26621 P).2 _ h2).2.1).symm.trans ((h_step_26621 P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := sum_eq_zero_of_finset_lem_4 hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact alg_hom_eq_zero_lem_16 X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (h_step_50168 P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.aux_sym_81 P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => alg_hom_eq_lem_349 X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.aux_sym_81 P (η / (X.x - algebraMap k K c)) =
        aux_sym_4713 X (b i) η / (b i - c) := by
      intro i
      rw [h_step_4462 i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        alg_hom_eq_lem_312 X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have aux_sym_6589 : (∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : aux_sym_9762 k K => y.val η) (hfin c)
    have hneg : ∀ i, aux_sym_4713 X (b i) η / (c - b i) = -(aux_sym_4713 X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [aux_sym_6589, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end aux_sym_5167.AuxNs6225.Val
