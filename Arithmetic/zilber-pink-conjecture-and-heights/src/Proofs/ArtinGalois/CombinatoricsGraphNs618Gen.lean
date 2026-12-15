module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ArtinGaloisNs1636

variable {X : Type*} [CoreArithmeticExtendNs4 X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem abs_subset_lem_4 {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (abs_subset_lem_4 hC n)).powerset.image _).powerset.image _)

theorem artin_galois_subset_of_abs_lem {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (mvpoly_poly_ideal_iff_lem_22 : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (artin_galois_subset_of_abs_lem hCf hC top bot inf sup mvpoly_poly_ideal_iff_lem_22 n hb)
    have f2 := hCf.image2 (· ⊓ ·) (abs_subset_lem_4 hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact mvpoly_poly_ideal_iff_lem_22 s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem artin_galois_eq_of_abs_lem_2 {C : Set X} :
    ∀ (l : List (FilteredRingGrading X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := artin_galois_eq_of_abs_lem_2 l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := FilteredRingGrading.convex_measure_mem_lem_232 x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem artin_galois_subset_lem_38 (c : ℝ≥0) (S : X) :
    Set.range (c • FilteredRingGrading.propIndicator S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, ← FilteredRingGrading.convex_measure_eq_lem_136, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs <;> simp
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs <;> simp

end ArtinGaloisNs1636

namespace ArtinGaloisNs570
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem fin_place_abs_le_lem {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.ConvexMeasureNs104 (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.ConvexMeasureNs104 U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (core_arithmetic_prop_lem_1546 Finset.univ fun j => c j • FilteredRingGrading.propIndicator (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with h_step_hyp_33144
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.ConvexMeasureNs104 (⊤ : h.W.M.Sub Unit) := CoreArithmeticNs170.ConvexMeasureNs104.gen h.W.convex_measure_mem_lem_316
  have hsub : ArtinGaloisNs1636.gen C k ⊆ {U | h.W.ConvexMeasureNs104 U} := by
    refine ArtinGaloisNs1636.artin_galois_subset_of_abs_lem hCf ?_ top (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)
      (fun _ ha _ hb => CoreArithmeticNs170.ConvexMeasureNs104.inf ha hb) (fun s hs hs' => ConvexMeasureNs826.abs_mem_lem_34 hs hs')
      (fun s hs hs' => ConvexMeasureNs826.abs_eq_lem_496 hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact CoreArithmeticNs170.ConvexMeasureNs104.bot Unit
    · exact hT j
  refine ⟨(ArtinGaloisNs1636.abs_subset_lem_4 hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • FilteredRingGrading.propIndicator (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (ArtinGaloisNs1636.artin_galois_subset_lem_38 (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := ArtinGaloisNs1636.artin_galois_eq_of_abs_lem_2 _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • FilteredRingGrading.propIndicator (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end ArtinGaloisNs570

end AnalyticZeroFree.Field
