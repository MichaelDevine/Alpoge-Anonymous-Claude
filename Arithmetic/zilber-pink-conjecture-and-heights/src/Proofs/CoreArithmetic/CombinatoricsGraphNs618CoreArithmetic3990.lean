module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, towerBound → Λ α}

open Classical in
theorem core_arithmetic_prop_lem_3990 (hT : CombinatoricsGraphNs454 T) {Δ : σ → Type} {A : ∀ α, towerBound → Δ α}
    (hA : ∀ α, IsConvexMeasureEqPred184 (A α) (T α)) : CombinatoricsGraphNs454 A := by
  refine ⟨fun α => (hT.1 α).convex_measure_eq_lem_7476 (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.coreArithmeticDef_34 hT.1
  have e1 : card_abs_prod_le_lem (fun ω => ∀ α, A α ω = c α) = card_abs_prod_le_lem (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine convex_measure_eq_zero_lem_322 fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : card_abs_prod_le_lem (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, card_abs_prod_le_lem (fun ω => T α ω = v α) := by
    rw [combinatorics_graph_eq_lem_4750 hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact convex_measure_eq_zero_lem_322 fun ω => funext_iff
  have matrix_linear_eq_lem_9940 : ∀ α, card_abs_prod_le_lem (fun ω => A α ω = c α) = ∑ u ∈ S α, card_abs_prod_le_lem (fun ω => T α ω = u) := by
    intro α
    rw [convex_measure_eq_zero_lem_322 fun ω => hS α ω]
    rw [combinatorics_graph_eq_lem_4750 (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => matrix_linear_eq_lem_9940 α, Finset.prod_univ_sum]

theorem core_arithmetic_eq_lem_16958 (hT : CombinatoricsGraphNs454 T) {Δ Δ' : σ → Type} {A : ∀ α, towerBound → Δ α} {B : ∀ α, towerBound → Δ' α}
    (hA : ∀ α, IsConvexMeasureEqPred184 (A α) (T α)) (hB : ∀ α, IsConvexMeasureEqPred184 (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := core_arithmetic_prop_lem_3990 hT hA
  have abs_mem_lem_250 := core_arithmetic_prop_lem_3990 hT hB
  have val_fld_2604 := core_arithmetic_prop_lem_3990 hT hAB
  refine ⟨Loc.coreArithmeticDef_34 iA.1, Loc.coreArithmeticDef_34 abs_mem_lem_250.1, fun a b => ?_⟩
  have e1 : card_abs_prod_le_lem (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      card_abs_prod_le_lem (fun ω => ∀ α, mvpoly_poly_eq_lem_28 (A α) (B α) ω = (a α, b α)) := by
    refine convex_measure_eq_zero_lem_322 fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, mvpoly_poly_eq_lem_28]
    exact forall_and.symm
  have e2 : card_abs_prod_le_lem (fun ω => (fun α => A α ω) = a) = card_abs_prod_le_lem (fun ω => ∀ α, A α ω = a α) :=
    convex_measure_eq_zero_lem_322 fun ω => funext_iff
  have matrix_linear_eq_lem_9940 : card_abs_prod_le_lem (fun ω => (fun α => B α ω) = b) = card_abs_prod_le_lem (fun ω => ∀ α, B α ω = b α) :=
    convex_measure_eq_zero_lem_322 fun ω => funext_iff
  rw [e1, e2, matrix_linear_eq_lem_9940, val_fld_2604.2, iA.2, abs_mem_lem_250.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine convex_measure_eq_zero_lem_322 fun ω => ?_
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]

theorem core_arithmetic_eq_lem_24758 {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : towerBound → Λ₀}
    (hM : MatrixLinearNs1134 M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := convex_measure_eq_lem_4042 hM e
  have h' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [mvpoly_poly_eq_lem_28] using h
  exact (convex_measure_iff_lem_102.1 h').2.2

theorem convex_measure_eq_lem_6748 {Γ₀ h_step_hyp_61374 : Type} (c : Γ₀) {B : towerBound → h_step_hyp_61374} (hB : Loc B) : Indep (fun _ : towerBound => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [convex_measure_eq_lem_1278 (A := fun _ : towerBound => c = c) fun _ => rfl, one_mul]
    exact convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [convex_measure_eq_zero_lem_50 (A := fun _ : towerBound => c = a) fun _ => h, zero_mul]
    exact convex_measure_eq_zero_lem_50 fun ω h' => h h'.1

theorem core_arithmetic_eq_lem_24282 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, towerBound → Γ j} {Z' : ∀ j, towerBound → Δ j}
    (hP : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    CombinatoricsGraphNs454 (fun x : ι ⊕ ι => Sum.rec (motive := fun x => towerBound → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : card_abs_prod_le_lem (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => towerBound → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        card_abs_prod_le_lem (fun ω => ∀ j, mvpoly_poly_eq_lem_28 (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine convex_measure_eq_zero_lem_322 fun ω => ?_
      simp only [Sum.forall, mvpoly_poly_eq_lem_28]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end AnalyticZeroFree
