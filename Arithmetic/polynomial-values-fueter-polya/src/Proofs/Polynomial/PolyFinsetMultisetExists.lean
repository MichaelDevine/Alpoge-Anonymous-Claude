module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open Polynomial

namespace PolyFinsetNs

theorem exists_of_finset_lem_5 (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end PolyFinsetNs

open PolyFinsetNs in
theorem aux_sym_10734 : polyFinsetEvalDef_6 := by
  intro L
  obtain ⟨x, hx⟩ := exists_of_finset_lem_5 (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := exists_of_finset_lem_5
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have aux_sym_8036 : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨aux_sym_8036, h₁⟩)

end aux_sym_5167.AuxNs288.AuxNs4518
