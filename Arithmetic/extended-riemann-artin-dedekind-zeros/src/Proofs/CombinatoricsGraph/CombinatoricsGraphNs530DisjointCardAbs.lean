module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CombinatoricsGraphNs530

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem disjoint_card_abs_ne_lem (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset CombinatoricsGraphNs16),
    ∃ J : Fin n → Finset CombinatoricsGraphNs16, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (ConvexMeasureStruct130 (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := disjoint_card_eq_lem I hq
    obtain ⟨J, matrix_eq_zero_lem_168, hd, hc⟩ := disjoint_card_abs_ne_lem q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset CombinatoricsGraphNs16) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (matrix_eq_zero_lem_168 i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (matrix_eq_zero_lem_168 j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (matrix_eq_zero_lem_168 i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem card_prod_mem_lem_22 (J : Finset CombinatoricsGraphNs16) : Fintype.card (ConvexMeasureStruct130 J) = ∏ n ∈ J, ConvexMeasureTypeclass.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def cardDef_114 {Γ : Type} [Fintype Γ] (J : Finset CombinatoricsGraphNs16) (h : Fintype.card (ConvexMeasureStruct130 J) = Fintype.card Γ) :
    towerBound → Γ :=
  fun ω => Fintype.equivOfCardEq h (IsPrimeLePred116 J ω)

theorem combinatorics_graph_iff_of_card_lem {Γ : Type} [Fintype Γ] (J : Finset CombinatoricsGraphNs16)
    (h : Fintype.card (ConvexMeasureStruct130 J) = Fintype.card Γ) (ω ω' : towerBound) :
    cardDef_114 J h ω = cardDef_114 J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold cardDef_114
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem combinatorics_graph_iff_lem_366 {Γ Δ : Type} {E : towerBound → Γ} {F : towerBound → Δ} {J K : Finset CombinatoricsGraphNs16}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : towerBound) : mvpoly_poly_eq_lem_28 E F ω = mvpoly_poly_eq_lem_28 E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem combinatorics_graph_iff_lem_254 {κ Γ : Type} [Fintype κ] {E : κ → towerBound → Γ} {J : κ → Finset CombinatoricsGraphNs16}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : towerBound) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem combinatorics_graph_prop_lem_368 {Γ : Type} {E : towerBound → Γ} {J : Finset CombinatoricsGraphNs16}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (WittSubspaceNs122.core_arithmetic_le_lem_6 J).Is E := by
  rw [convex_measure_iff_lem_158]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : towerBound) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem combinatorics_graph_prop_lem_682 {Γ : Type} {E : towerBound → Γ} {J : Finset CombinatoricsGraphNs16}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set CombinatoricsGraphNs16) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end ArtinDedekindLSeries.ArtinGaloisNs38.CombinatoricsGraphNs530

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 ArtinDedekindLSeries.ArtinGaloisNs38.CombinatoricsGraphNs530

theorem disjoint_exists_lem_44 {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset CombinatoricsGraphNs16) :
    ∃ (X : Fin (r + 1) × ν → towerBound → Γ) (T : towerBound → Θ) (B : Fin (r + 1) → WittSubspaceNs122) (J : Finset CombinatoricsGraphNs16),
      Disjoint I J ∧ DependsOn (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) (J : Set CombinatoricsGraphNs16) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (mvpoly_poly_eq_lem_28 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).IsConvexMeasureLePred66 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨IsComplexAnalyticEqPred252, h_subset_hyp_46, h_card_hyp_30⟩ := disjoint_card_eq_lem I (Fintype.card_pos (α := Θ))
  obtain ⟨IsDerivSumMemPred, h_mem_hyp_3164, h_eq_hyp_4166, hcF⟩ := disjoint_card_abs_ne_lem (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ IsComplexAnalyticEqPred252)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set MatrixLinearNs1768 : Fin (r + 1) × ν → Finset CombinatoricsGraphNs16 := fun x => IsDerivSumMemPred (e x) with hJx
  have hcx : ∀ x, Fintype.card (ConvexMeasureStruct130 (MatrixLinearNs1768 x)) = Fintype.card Γ := fun x => hcF (e x)
  have h_step_hyp_16180 : ∀ x, Disjoint IsComplexAnalyticEqPred252 (MatrixLinearNs1768 x) := fun x => (Finset.disjoint_union_left.1 (h_mem_hyp_3164 (e x))).2
  have hxI : ∀ x, Disjoint I (MatrixLinearNs1768 x) := fun x => (Finset.disjoint_union_left.1 (h_mem_hyp_3164 (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (MatrixLinearNs1768 x) (MatrixLinearNs1768 y) := fun x y h => h_eq_hyp_4166 _ _ (e.injective.ne h)
  let T : towerBound → Θ := cardDef_114 IsComplexAnalyticEqPred252 h_card_hyp_30
  let X : Fin (r + 1) × ν → towerBound → Γ := fun x => cardDef_114 (MatrixLinearNs1768 x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ IsComplexAnalyticEqPred252, ω n = ω' n := combinatorics_graph_iff_of_card_lem IsComplexAnalyticEqPred252 h_card_hyp_30
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ MatrixLinearNs1768 x, ω n = ω' n := fun x => combinatorics_graph_iff_of_card_lem _ _
  have hP := combinatorics_graph_iff_lem_366 (combinatorics_graph_iff_lem_254 hX) hT
  have h_eq_hyp_6708 : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint MatrixLinearNs1768 :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion MatrixLinearNs1768) IsComplexAnalyticEqPred252 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (h_step_hyp_16180 x).symm
  refine ⟨X, T, fun l => WittSubspaceNs122.core_arithmetic_le_lem_6 (IsComplexAnalyticEqPred252 ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => MatrixLinearNs1768 x.1), Finset.univ.biUnion MatrixLinearNs1768 ∪ IsComplexAnalyticEqPred252, ?_, combinatorics_graph_prop_lem_682 hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, h_subset_hyp_46⟩
  · refine convex_measure_prop_of_card_lem_18 (combinatorics_graph_prop_lem_368 hP) ?_
    calc Fintype.card (ConvexMeasureStruct130 (Finset.univ.biUnion MatrixLinearNs1768 ∪ IsComplexAnalyticEqPred252))
        = (∏ x, ∏ n ∈ MatrixLinearNs1768 x, ConvexMeasureTypeclass.size n) * ∏ n ∈ IsComplexAnalyticEqPred252, ConvexMeasureTypeclass.size n := by
          rw [card_prod_mem_lem_22, Finset.prod_union hdU, Finset.prod_biUnion h_eq_hyp_6708]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← card_prod_mem_lem_22, hcx, h_card_hyp_30]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem MatrixLinearNs1768 (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact combinatorics_graph_prop_lem_368 (combinatorics_graph_iff_lem_366 hT (combinatorics_graph_iff_lem_254 fun x => hX x.1))
  · intro l
    refine convex_measure_prop_of_disjoint_lem_6 (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => MatrixLinearNs1768 x.1) ?_ (combinatorics_graph_prop_lem_682 (combinatorics_graph_iff_lem_254 fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => h_step_hyp_16180 y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end ArtinDedekindLSeries.ArtinGaloisNs38
