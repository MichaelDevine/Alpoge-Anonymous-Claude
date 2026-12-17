import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_32101 : auxDef_1693 := by
  intro hR hG hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i r e c ha ha' hl
  obtain ⟨φ, hφ, aux_sym_8036⟩ := hP L Ω F t ht hg X b S M hM hB (a + a' + i) (fun β' => if β' = β then i else 0) r e
    (by omega) hl.span hl.on fun v aux_sym_6589 => by
      have : ∑ β' ∈ S.aux_sym_1207 with β'.1 = v, ((if β' = β then i else 0 : ℕ) : ℤ) ≤ i := by
        push_cast
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega
      have hi : (0 : ℤ) ≤ i := by positivity
      nlinarith
  let ψ : Fin i → Fin r := fun N => φ ⟨(β, N.1 + 1), hβ, by simp⟩
  have hψ : Function.Injective ψ := fun N N' h => by
    have := congrArg (fun p => p.1.2) (hφ h)
    exact Fin.ext (by simpa using this)
  have red := (hR L Ω F t ht hg X b S M hM).2 (a + a' + i) β.1
  have aux_sym_5421 : ∀ N, (4 * i - a - a' : ℝ) * M.aux_decl_49 β / 2 ≤ aux_sym_6360 (b.1 (c (ψ N))) := fun N => by
    obtain ⟨s, hs, h⟩ := hl.lead (ψ N)
    have hm : e (ψ N) ∈ X.R (a + a' + i) 0 := hl.span ▸ Submodule.subset_span ⟨_, rfl⟩
    have hle := ((red.2.2.2.1 (by omega)).2 _ hm).trans (aux_eq_lem_14122 hl.on _).le
    exact hG L Ω F t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs _ _ (hl.size _).1 h
      ((red.2.2.1 _ hle).1 (aux_sym_8036 ⟨(β, N.1 + 1), hβ, by simp⟩).1)
  calc (i : ℝ) * ((4 * i - a - a') * M.aux_decl_49 β / 2) = ∑ _N : Fin i, (4 * i - a - a' : ℝ) * M.aux_decl_49 β / 2 := by simp
    _ ≤ ∑ N, aux_sym_6360 (b.1 (c (ψ N))) := Finset.sum_le_sum fun N _ => aux_sym_5421 N
    _ = ∑ l ∈ Finset.univ.map ⟨ψ, hψ⟩, aux_sym_6360 (b.1 (c l)) := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => aux_le_lem_9167 (hl.size l).2

end aux_sym_5167.AuxNs6291.AuxNs417
