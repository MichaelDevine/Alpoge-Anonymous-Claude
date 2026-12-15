module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois182
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {σ : Type}


theorem artin_galois_prop_lem_182 {Γ : Type} (Z : towerBound → Γ) (u : σ → h.W.M.F) (l : List σ) (hu : ∀ j ∈ l, ConvexMeasureConeNs2 Z (u j)) :
    ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (closed_abs_eq_lem_2 Z).1.zero
  | cons j l ih =>
    exact (closed_abs_eq_lem_2 Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem artin_galois_prop_lem_2560 (u : σ → h.W.M.F) (hu : ∀ j, ConvexMeasureConeNs14 (u j)) (l : List σ) :
    ConvexMeasureConeNs14 ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact fun _ _ => by simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.convex_measure_prop_lem_88.2.1 _ _ (hu j) ih

theorem artin_galois_eq_zero_lem_954 {I K : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 I) x) (hIK : I ⊆ K) : ConvexMeasureConeNs2 (IsPrimeLePred116 K) x :=
  hx.mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 ((ConvexMeasureNs182.convex_measure_eq_lem_6710 I).mono (by exact_mod_cast hIK)))

variable [DecidableEq σ]

theorem disjoint_mem_lem_12 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (u : σ → h.W.M.F)
    (I : σ → Finset CombinatoricsGraphNs16) (hu : ∀ j, CoreArithmeticNs3832 h (u j)) (huf : ∀ j, ConvexMeasureConeNs2 (IsPrimeLePred116 (I j)) (u j))
    (hu0 : ∀ j, ConvexMeasureConeNs14 (u j)) (S : Set σ) (h_step_hyp_306 : ∀ j ∈ S, tensorLiouvilleDef_126 y (u j) = 0) :
    ∀ (l : List σ) (K : Finset CombinatoricsGraphNs16) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → ConvexMeasureConeNs2 (IsPrimeLePred116 K) x → ConvexMeasureConeNs14 x →
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 x) ≤ (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.artin_galois_eq_lem_1964
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have h_step_hyp_29216 : ConvexMeasureConeNs2 (IsPrimeLePred116 (I j ∪ l.toFinset.biUnion I)) (u j) := artin_galois_eq_zero_lem_954 (huf j) Finset.subset_union_left
    have h_le_hyp_9956 : ConvexMeasureConeNs2 (IsPrimeLePred116 (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      artin_galois_prop_lem_182 _ u l fun k hk => artin_galois_eq_zero_lem_954 (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have h_eq_hyp_7968 := (convex_measure_eq_lem_3186 (AnalyticZeroFree.prime_eq_zero_of_disjoint_lem hKM) hx0 hx h_step_hyp_29216 h_le_hyp_9956).2
    rw [h_eq_hyp_7968]
    obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := hu j
    have h_step_hyp_45132 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := core_arithmetic_le_of_prime_lem_84 hI p (AnalyticZeroFree.prime_eq_zero_of_disjoint_lem h_step_hyp_45132) polynomial_rings_lt_lem_106 (by rw [matrix_linear_eq_lem_2406]; exact huf j) hx hx0.integrable_integral_eq_of_tendsto_lem hy
    rw [matrix_linear_eq_lem_2406, h_step_hyp_306 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((closed_abs_eq_lem_2 _).1.box _ (artin_galois_eq_zero_lem_954 hx Finset.subset_union_left) _
        (artin_galois_eq_zero_lem_954 (huf j) Finset.subset_union_right)) (h.convex_measure_prop_lem_88.2.1 _ _ hx0 (hu0 j)))

theorem disjoint_mem_lem_8 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (u : σ → h.W.M.F)
    (I : σ → Finset CombinatoricsGraphNs16) (hu : ∀ j, CoreArithmeticNs3832 h (u j)) (huf : ∀ j, ConvexMeasureConeNs2 (IsPrimeLePred116 (I j)) (u j))
    (hu0 : ∀ j, ConvexMeasureConeNs14 (u j)) (i : σ) (h_step_hyp_306 : ∀ j, j ≠ i → tensorLiouvilleDef_126 y (u j) = 0) (J : Finset CombinatoricsGraphNs16) (ρ : h.W.M.F)
    (hρ : ConvexMeasureConeNs2 (IsPrimeLePred116 J) ρ) (h_lt_hyp_894 : ConvexMeasureConeNs14 ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (u i ⊞₂ ρ)) ≤
        (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  haveI := h.toExt.artin_galois_eq_lem_1964
  induction l with
  | nil => intro hi; simp at hi
  | cons j l ih =>
    intro hi hnd matrix_eq_zero_lem_168 hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have h_eq_hyp_502 : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => matrix_eq_zero_lem_168 k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have h_step_hyp_61048 : Disjoint J (I j) := matrix_eq_zero_lem_168 j (by simp)
    have h_finite_hyp_214 : ConvexMeasureConeNs2 (IsPrimeLePred116 (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      artin_galois_prop_lem_182 _ u l fun k hk => artin_galois_eq_zero_lem_954 (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := artin_galois_prop_lem_2560 u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨h_step_hyp_61048, h_eq_hyp_502⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := convex_measure_eq_lem_5090 _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (convex_measure_eq_lem_3186 (AnalyticZeroFree.prime_eq_zero_of_disjoint_lem hM) h_lt_hyp_894 hρ (artin_galois_eq_zero_lem_954 (huf j) Finset.subset_union_left)
              (artin_galois_eq_zero_lem_954 h_finite_hyp_214 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [convex_measure_eq_lem_5090 ρ (u j)]
      rw [he]
      exact disjoint_mem_lem_12 hI p hy u I hu huf hu0 {k | k ≠ j} (fun k hk => h_step_hyp_306 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, matrix_eq_zero_lem_168 k (by simp [hk])⟩) hp.2
        ((closed_abs_eq_lem_2 _).1.box _ (artin_galois_eq_zero_lem_954 (huf j) Finset.subset_union_left) _
          (artin_galois_eq_zero_lem_954 hρ Finset.subset_union_right)) (h.convex_measure_prop_lem_88.2.1 _ _ (hu0 j) h_lt_hyp_894)
    · have artin_galois_eq_lem_4524 : i ∈ l := by
        rcases List.mem_cons.mp hi with h' | h'
        · exact absurd h'.symm hji
        · exact h'
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨h_eq_hyp_502, h_step_hyp_61048⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [convex_measure_eq_lem_5090 _ ρ, convex_measure_eq_lem_5090 (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (convex_measure_eq_lem_3186 (AnalyticZeroFree.prime_eq_zero_of_disjoint_lem hM) h_lt_hyp_894 hρ (artin_galois_eq_zero_lem_954 h_finite_hyp_214 Finset.subset_union_left)
              (artin_galois_eq_zero_lem_954 (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [convex_measure_eq_lem_5090 ρ]
      rw [he]
      obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := hu j
      have h_step_hyp_45132 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, h_step_hyp_61048.symm⟩
      have hoff := core_arithmetic_le_of_prime_lem_84 hI p (AnalyticZeroFree.prime_eq_zero_of_disjoint_lem h_step_hyp_45132) polynomial_rings_lt_lem_106 (by rw [matrix_linear_eq_lem_2406]; exact huf j)
        ((closed_abs_eq_lem_2 _).1.box _ (artin_galois_eq_zero_lem_954 h_finite_hyp_214 Finset.subset_union_left) _ (artin_galois_eq_zero_lem_954 hρ Finset.subset_union_right))
        (h.convex_measure_prop_lem_88.2.1 _ _ hF0 h_lt_hyp_894).integrable_integral_eq_of_tendsto_lem hy
      rw [matrix_linear_eq_lem_2406, h_step_hyp_306 j hji, add_zero] at hoff
      exact (ih artin_galois_eq_lem_4524 hnd.2 (fun k hk => matrix_eq_zero_lem_168 k (by simp [hk])) hp.2).trans hoff

end AnalyticZeroFree.Field.Quantitative
