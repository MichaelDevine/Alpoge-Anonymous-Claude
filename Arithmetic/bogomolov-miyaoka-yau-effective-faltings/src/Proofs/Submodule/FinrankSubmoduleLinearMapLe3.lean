import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

private theorem finrank_linear_map_le_of_submodule_lem_4 {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem aux_sym_7159 : auxDef_9083 := by
  intro cl hI h_step_23426 k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ aux_sym_2928 k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have h_step_25692 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
  have : FiniteDimensional k (aux_sym_2217 k E) := cl.fld_1753 k F E
  have hLE := cl.fld_1690 k F E (by omega)
  obtain ⟨h_step_3226, h_step_13981⟩ := (hI k F F (aux_sym_2217 k E)).2 (aux_sym_2217 k E)
  have : FiniteDimensional k (box (aux_sym_2217 k E) (aux_sym_2217 k E)) := h_step_13981 inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (aux_sym_2217 k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (aux_sym_2928 k F : ℤ) - 7 + m * (2 * aux_sym_2928 k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).aux_sym_377 = 8 * (aux_sym_2928 k F : ℤ) - 8 + m * (2 * aux_sym_2928 k F - 2) := by
      rw [aux_lem_25787, aux_lem_25787, aux_eq_lem_11932, cl.fld_1093 k F X, hE]
      ring
    rw [cl.fld_1690 k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * aux_sym_2928 k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((aux_sym_2928 k F : ℤ) - 1) * (9 * aux_sym_2928 k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [aux_lem_30857, inf_top_eq, h_step_3226]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D (m + 1) =
          (box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D m) ⊓ LinearMap.ker (aux_sym_7426 X.D m) := by
        rw [linear_map_eq_of_derivation_lem_2, inf_assoc]
      have aux_sym_5060 : (box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D m).map (aux_sym_7426 X.D m) ≤ aux_sym_2217 k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (h_step_23426 k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (aux_sym_2217 k (E + E + (m : ℤ) • X.K)) := cl.fld_1753 k F _
      have hst := finrank_linear_map_le_of_submodule_lem_4 (box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D m) (aux_sym_7426 X.D m) _ aux_sym_5060
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D m) : ℤ) ≤
          finrank k ↥(box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D (m + 1)) + finrank k (aux_sym_2217 k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((aux_sym_2928 k F : ℤ) - 1) * (9 * aux_sym_2928 k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((aux_sym_2928 k F : ℤ) - 1) * (9 * aux_sym_2928 k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (aux_sym_2928 k F : ℤ) - 7 + m * (2 * aux_sym_2928 k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * aux_sym_2928 k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((aux_sym_2928 k F : ℤ) - 1) * (9 * aux_sym_2928 k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end aux_sym_5167.AuxNs6291.AuxNs417
