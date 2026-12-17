module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero11
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Measure.MeasureFilterDist26
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Finset.FinsetMod34
import Proofs.Measure.MeasureSubgroupTendstoDefs2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace GaloisNumberFieldNs69

variable {X : Type*} [aux_sym_7861 X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem aux_lem_3204 {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (aux_lem_3204 hC n)).powerset.image _).powerset.image _)

theorem aux_subset_lem_213 {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (aux_sym_6543 : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (aux_subset_lem_213 hCf hC top bot inf sup aux_sym_6543 n hb)
    have f2 := hCf.image2 (· ⊓ ·) (aux_lem_3204 hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact aux_sym_6543 s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem list_mem_lem_2 {C : Set X} :
    ∀ (l : List (aux_sym_6440 X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, aux_sym_6440.aux_sym_8603]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := list_mem_lem_2 l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := aux_sym_6440.aux_mem_lem_1134 x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem subset_of_nnreal_lem (c : ℝ≥0) (S : X) :
    Set.range (c • aux_sym_6440.aux_sym_294 S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, ← aux_sym_6440.aux_eq_lem_274, aux_sym_6440.aux_sym_8603]
    split_ifs <;> simp
  · rw [aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_sym_4019]
    split_ifs <;> simp

end GaloisNumberFieldNs69

namespace GaloisNumberFieldNs25
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem finset_lem_2 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.AuxNs457 (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.AuxNs457 U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (aux_sym_4518 Finset.univ fun j => c j • aux_sym_6440.aux_sym_294 (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with h_step_29206
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.AuxNs457 (⊤ : h.W.M.Sub Unit) := AuxStruct26.AuxNs457.gen h.W.aux_mem_lem_1565
  have hsub : GaloisNumberFieldNs69.gen C k ⊆ {U | h.W.AuxNs457 U} := by
    refine GaloisNumberFieldNs69.aux_subset_lem_213 hCf ?_ top (AuxStruct26.AuxNs457.bot Unit)
      (fun _ ha _ hb => AuxStruct26.AuxNs457.inf ha hb) (fun s hs hs' => aux_sym_3844.aux_lem_2566 hs hs')
      (fun s hs hs' => aux_sym_3844.aux_lem_10398 hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact AuxStruct26.AuxNs457.bot Unit
    · exact hT j
  refine ⟨(GaloisNumberFieldNs69.aux_lem_3204 hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • aux_sym_6440.aux_sym_294 (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (GaloisNumberFieldNs69.subset_of_nnreal_lem (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := GaloisNumberFieldNs69.list_mem_lem_2 _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • aux_sym_6440.aux_sym_294 (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end GaloisNumberFieldNs25

end aux_sym_9833.Field
