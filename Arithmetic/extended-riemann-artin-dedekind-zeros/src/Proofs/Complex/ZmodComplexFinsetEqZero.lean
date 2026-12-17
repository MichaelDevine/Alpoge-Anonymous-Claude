module

public import Proofs.Galois.GaloisNumberFieldPoly3

@[expose] public section

namespace aux_sym_9833.AuxNs1361

theorem sum_eq_zero_of_complex_lem_3 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ c, complexDef_448 N χ c = 0 := by
  classical
  have h1 : ∑ c, complexDef_448 N χ c = ∑ u : (ZMod N)ˣ, χ (u : ZMod N) :=
    Fintype.sum_equiv (IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ)).toEquiv
      _ _ (fun _ => rfl)
  have h2 : ∑ u : (ZMod N)ˣ, χ (u : ZMod N) = ∑ a : ZMod N, χ a := by
    have hm := Finset.sum_map (Finset.univ : Finset (ZMod N)ˣ)
      ⟨((↑) : (ZMod N)ˣ → ZMod N), Units.val_injective⟩ (fun a => χ a)
    refine Eq.trans hm.symm ?_
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    apply MulChar.map_nonunit
    rintro ⟨u, rfl⟩
    exact ha (Finset.mem_map_of_mem _ (Finset.mem_univ u))
  rw [h1, h2]
  exact MulChar.sum_eq_zero_of_ne_one hχ

end aux_sym_9833.AuxNs1361
