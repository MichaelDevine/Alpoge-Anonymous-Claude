module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3990

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

namespace CoreArithmeticNs712

theorem disjoint_exists_lem_16 {D Γ : Type} [DecidableEq D] {V : towerBound → Γ} (hV : Loc V) (J : Finset CombinatoricsGraphNs16)
    (s : Finset D) : ∃ (h : D → convexMeasureDef_312) (I : D → Finset CombinatoricsGraphNs16), (∀ j ∈ s, DependsOn (convex_measure_eq_lem_1760 (h j) V) (I j : Set CombinatoricsGraphNs16)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := disjoint_exists_lem_28 hV (J ∪ s.biUnion I)
    have matrix_eq_zero_lem_168 : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have coeff_ne_zero_of_val_lem : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (coeff_ne_zero_of_val_lem j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact matrix_eq_zero_lem_168
      · simp only [Function.update_of_ne (coeff_ne_zero_of_val_lem j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with h_ne_hyp_46 | hjs
        · exact absurd h_ne_hyp_46.symm hij
        · simp only [Function.update_self, Function.update_of_ne (coeff_ne_zero_of_val_lem j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with h_ne_hyp_46 | hjs
        · subst h_ne_hyp_46
          simp only [Function.update_self, Function.update_of_ne (coeff_ne_zero_of_val_lem i his)]
          exact hs i his
        · simp only [Function.update_of_ne (coeff_ne_zero_of_val_lem i his), Function.update_of_ne (coeff_ne_zero_of_val_lem j hjs)]
          exact h3 i his j hjs hij

theorem convex_measure_eq_lem_5208 {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, towerBound → Γ j} {I : D → Finset CombinatoricsGraphNs16}
    (h : ∀ j, DependsOn (Y j) (I j : Set CombinatoricsGraphNs16)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem core_arithmetic_eq_lem_2920 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) (g : convexMeasureDef_312) :
    CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (Z α) := by
  refine ⟨fun α => (h.1 α).convex_measure_eq_lem_1760 g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.coreArithmeticDef_34 h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, convex_measure_eq_lem_1760 g (Z α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => ∀ α, Z α ω = c α) from rfl, convex_measure_eq_lem_3330 g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => convex_measure_eq_lem_1760 g (Z α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => Z α ω = c α) from rfl, convex_measure_eq_lem_3330 g hl']

end CoreArithmeticNs712

theorem core_arithmetic_eq_lem_6616 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, towerBound → Γ α} {B : ∀ α, towerBound → Δ α}
    (h : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (mvpoly_poly_eq_lem_28 (A α) (B α))) := fun α => (h.1 α).convex_measure_eq_lem_52.fintype
  let T : ∀ α, towerBound → Set.range (mvpoly_poly_eq_lem_28 (A α) (B α)) := fun α ω => ⟨mvpoly_poly_eq_lem_28 (A α) (B α) ω, ω, rfl⟩
  have hT : CombinatoricsGraphNs454 T := by
    refine ⟨fun α => (h.1 α).convex_measure_eq_lem_7476 fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : card_abs_prod_le_lem (fun ω => ∀ α, T α ω = c α) = card_abs_prod_le_lem (fun ω => ∀ α, mvpoly_poly_eq_lem_28 (A α) (B α) ω = (c α).1) :=
      convex_measure_eq_zero_lem_322 fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => convex_measure_eq_zero_lem_322 fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact AnalyticZeroFree.core_arithmetic_eq_lem_16958 hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem core_arithmetic_eq_lem_5472 {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → towerBound → Γ}
    (hL : MatrixLinearNs1134 fun ω j => L j ω) {Z : towerBound → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : towerBound → Γ} (hℓ : MatrixLinearNs1134 ℓ)
    {W : towerBound → Δ} (hW : Loc W) :
    ∃ g : D → convexMeasureDef_312, (∀ j, convex_measure_eq_lem_1760 (g j) ℓ = L j) ∧ CombinatoricsGraphNs454 (fun j => mvpoly_poly_eq_lem_28 (L j) (convex_measure_eq_lem_1760 (g j) W)) ∧
      Indep (fun ω j => (L j ω, convex_measure_eq_lem_1760 (g j) W ω)) Z := by
  obtain ⟨ConvexMeasureNs1902, h_lt_hyp_1466⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := CoreArithmeticNs712.disjoint_exists_lem_16 (hℓ.1.mvpoly_poly_eq_lem_28 hW) ConvexMeasureNs1902 (Finset.univ : Finset D)
  let C : D → towerBound → Γ × Δ := fun j => convex_measure_eq_lem_1760 (h j) (mvpoly_poly_eq_lem_28 ℓ W)
  have h_step_hyp_53434 : ∀ j, DependsOn (C j) (I j : Set CombinatoricsGraphNs16) := fun j => h1 j (Finset.mem_univ _)
  have h_eq_hyp_6708 : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) ConvexMeasureNs1902 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have h_step_hyp_29498 : ∀ j, DependsOn (convex_measure_eq_lem_1760 (h j) ℓ) (I j : Set CombinatoricsGraphNs16) := fun j =>
    convex_measure_prop_lem_664 (h_step_hyp_53434 j) fun ω ω' e => congrArg Prod.fst e
  have h_step_hyp_98 : MatrixLinearNs1134 fun ω j => convex_measure_eq_lem_1760 (h j) ℓ ω :=
    convex_measure_iff_lem_316.2 ⟨fun j => hℓ.convex_measure_eq_lem_1760 (h j), convex_measure_prop_of_disjoint_lem_26 h_step_hyp_29498 h_eq_hyp_6708⟩
  have h_le_hyp_10418 : Indep (fun ω j => convex_measure_eq_lem_1760 (h j) ℓ ω) Z := convex_measure_prop_of_disjoint_lem_2 (CoreArithmeticNs712.convex_measure_eq_lem_5208 h_step_hyp_29498) h_lt_hyp_1466 hdis
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := combinatorics_graph_eq_lem_380 (h_le_hyp_10418.1.mvpoly_poly_eq_lem_28 h_le_hyp_10418.2.1) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1)
    (convex_measure_prop_lem_172 h_le_hyp_10418 hi (core_arithmetic_eq_lem_17486 h_step_hyp_98 hL) fun _ => rfl)
  have c1 : ∀ j, convex_measure_eq_lem_1760 (k * h j) ℓ = L j := by
    intro j
    rw [witt_subspace_eq_lem_1874]
    funext ω
    exact congrFun (congrFun schemes_curves_mem_lem_272 ω) j
  have c2 : ∀ j, mvpoly_poly_eq_lem_28 (L j) (convex_measure_eq_lem_1760 (k * h j) W) = convex_measure_eq_lem_1760 k (C j) := by
    intro j
    rw [← c1 j, witt_subspace_eq_lem_1874, witt_subspace_eq_lem_1874]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => mvpoly_poly_eq_lem_28 (L j) (convex_measure_eq_lem_1760 (k * h j) W)) = fun j => convex_measure_eq_lem_1760 k (C j) from funext c2]
    exact CoreArithmeticNs712.core_arithmetic_eq_lem_2920 (convex_measure_prop_of_disjoint_lem_26 h_step_hyp_53434 h_eq_hyp_6708) k
  · have e : (fun ω j => (L j ω, convex_measure_eq_lem_1760 (k * h j) W ω)) = convex_measure_eq_lem_1760 k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have h_eq_hyp_8466 : Indep (fun ω j => C j ω) Z := convex_measure_prop_of_disjoint_lem_2 (CoreArithmeticNs712.convex_measure_eq_lem_5208 h_step_hyp_53434) h_lt_hyp_1466 hdis
    have := h_eq_hyp_8466.convex_measure_eq_lem_1760 k
    rw [core_arithmetic_eq_lem_1694] at this
    rw [e]
    exact this

end AnalyticZeroFree.Field
