module
public import Proofs.PolynomialRings.ConvexMeasureNs62PolynomialRingsDvd

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem combinatorics_graph_prop_lem_1258 {M Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : IsAbelianHeightsExistsPred136 M Λ₁ s₁) (hs₂ : IsAbelianHeightsExistsPred136 M Λ₂ s₂) {k : Type} [Field k]
    {a c d : ℂ → k} {e : ℕ} {l : k} (he : 0 < e) (hl : l ≠ 0) (h2 : (2 : k) ≠ 0)
    (coreArithmeticDef_2274 : C l * sumProdDef_10 a c d s₁ ^ e * prodDef_124 a s₂ ^ e =
      C l * sumProdDef_10 a c d s₂ ^ e * prodDef_124 a s₁ ^ e)
    (ha : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice))
    (hcd : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u)
    (h_step_hyp_59630 : ∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) : Λ₁.lattice ≤ Λ₂.lattice := by
  obtain ⟨-, -, h_inj_hyp_18, h_step_hyp_21980⟩ := hs₁
  obtain ⟨hle₂, h_mem_hyp_4182, -, -⟩ := hs₂
  have hsub : ∀ t ∈ s₁, t ∈ s₁ ∪ s₂ := fun t ht ↦ Finset.mem_union_left _ ht
  have hcard : ∀ t ∈ s₁, ((s₁.filter (fun u ↦ a u = a t)).card : k) ≠ 0 := by
    intro t ht
    set F := s₁.filter (fun u ↦ a u = a t)
    have htF : t ∈ F := Finset.mem_filter.mpr ⟨ht, rfl⟩
    have h_step_hyp_7138 : F ⊆ insert t (F.filter (fun u ↦ t + u ∈ M.lattice)) := by
      intro u hu
      obtain ⟨hu₁, hau⟩ := Finset.mem_filter.mp hu
      rcases (ha t (hsub t ht) u (hsub u hu₁)).mp hau.symm with h | h
      · exact Finset.mem_insert.mpr (Or.inl (h_inj_hyp_18 t ht u hu₁ h).symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)
    have h_val_hyp_138 : (F.filter (fun u ↦ t + u ∈ M.lattice)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v core_arithmetic_eq_lem_15176 ↦ ?_
      obtain ⟨hu', htu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv', htv⟩ := Finset.mem_filter.mp core_arithmetic_eq_lem_15176
      refine h_inj_hyp_18 u (Finset.mem_filter.mp hu').1 v (Finset.mem_filter.mp hv').1 ?_
      simpa using M.lattice.sub_mem htu htv
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨t, htF⟩
    have h_sum_hyp_116 : F.card ≤ 2 :=
      (Finset.card_le_card h_step_hyp_7138).trans ((Finset.card_insert_le _ _).trans (by omega))
    interval_cases F.card
    · simp
    · simpa using h2
  have hsum : ∀ t ∈ s₁, ∀ f : ℂ → k, (∀ u ∈ s₁, a u = a t → f u = f t) →
      ∑ u ∈ s₁.filter (fun u ↦ a u = a t), f u =
        ((s₁.filter (fun u ↦ a u = a t)).card : k) * f t := by
    intro t _ f hf
    rw [Finset.sum_congr rfl fun u hu ↦
      hf u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2, Finset.sum_const, nsmul_eq_mul]
  have hex := polynomial_rings_exists_of_sum_lem_8 he hl coreArithmeticDef_2274 fun t ht ↦ by
    rw [hsum t ht c fun u hu h ↦ (hcd u (hsub u hu) t (hsub t ht) h).1,
      hsum t ht d fun u hu h ↦ (hcd u (hsub u hu) t (hsub t ht) h).2]
    exact (h_step_hyp_59630 t (hsub t ht)).imp (mul_ne_zero (hcard t ht)) (mul_ne_zero (hcard t ht))
  have hmem : ∀ t ∈ s₁, t ∈ Λ₂.lattice := by
    intro t ht
    obtain ⟨u, hu, hau⟩ := hex t ht
    have hu₂ := (h_mem_hyp_4182 u hu).1
    rcases (ha t (hsub t ht) u (Finset.mem_union_right _ hu)).mp hau.symm with h | h
    · simpa using Λ₂.lattice.add_mem (hle₂ h) hu₂
    · simpa using Λ₂.lattice.sub_mem (hle₂ h) hu₂
  intro z hz
  rcases h_step_hyp_21980 z hz with h | ⟨t, ht, h⟩
  · exact hle₂ h
  · simpa using Λ₂.lattice.add_mem (hle₂ h) (hmem t ht)

theorem combinatorics_graph_prop_lem_990 {M Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : IsAbelianHeightsExistsPred136 M Λ₁ s₁) (hs₂ : IsAbelianHeightsExistsPred136 M Λ₂ s₂) {k : Type} [Field k]
    {a c d : ℂ → k} {e : ℕ} {l : k} (he : 0 < e) (hl : l ≠ 0) (h2 : (2 : k) ≠ 0)
    (coreArithmeticDef_2274 : C l * sumProdDef_10 a c d s₁ ^ e * prodDef_124 a s₂ ^ e =
      C l * sumProdDef_10 a c d s₂ ^ e * prodDef_124 a s₁ ^ e)
    (ha : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice))
    (hcd : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u)
    (h_step_hyp_59630 : ∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) : Λ₁.lattice = Λ₂.lattice := by
  refine le_antisymm (combinatorics_graph_prop_lem_1258 hs₁ hs₂ he hl h2 coreArithmeticDef_2274 ha hcd h_step_hyp_59630) ?_
  rw [Finset.union_comm] at ha hcd h_step_hyp_59630
  exact combinatorics_graph_prop_lem_1258 hs₂ hs₁ he hl h2 coreArithmeticDef_2274.symm ha hcd h_step_hyp_59630

end Corollaries.ConvexMeasureNs62
