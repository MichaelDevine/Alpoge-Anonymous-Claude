module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

open Polynomial

namespace CombinatoricsGraphNs248

theorem combinatorics_graph_eq_lem_1012 (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end CombinatoricsGraphNs248

open CombinatoricsGraphNs248 in
theorem combinatorics_graph_eq_lem_6222 : IsPolynomialRingsExistsPred304 := by
  intro L
  obtain ⟨x, hx⟩ := combinatorics_graph_eq_lem_1012 (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := combinatorics_graph_eq_lem_1012
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have coeff_ne_zero_of_val_lem : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨coeff_ne_zero_of_val_lem, h₁⟩)

end Arithmetic2.Deduction.BinaryValues
