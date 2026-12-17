import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly72
import Proofs.Valuation.ValuationDerivationMvpolyLe4

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_5167.AuxNs890.aux_sym_7242
open aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093 (aux_lem_26811 aux_lem_29283)

theorem aux_lem_17195 : auxDef_2891 := by
  intro present dual ext pole G G' hL aux_sym_8186 aux_sym_9085 alg model s n m N r X e t hs he ht hm f hfe aux_sym_5417 O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, aux_sym_9871⟩ := present.aux_decl_143 X hs
  have h₁ : s ≤ G (G s) := hG.aux_sym_582 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := aux_le_lem_7517 hG s
  obtain ⟨hP, hD⟩ := aux_sym_6047.aux_lem_20244 h₀ hx top hT (s := G (G s)) ⟨aux_sym_9871.1.trans h₂, fun b => aux_sym_10705 h₂ (aux_sym_9871.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => aux_sym_10705 (hL.le (i := 2) h₂ (by norm_num)) (aux_sym_9871.2 _)⟩, by simp [aux_sym_6047.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have aux_sym_5070 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : AuxNs1828 := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := le_of_submodule_lem_15 dual ext pole hG aux_sym_8186 aux_sym_9085 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ aux_sym_10705 (hG.aux_sym_117 _).le (aux_lem_26811 aux_sym_8186 E (he.2 i))) (inv_ne_zero aux_sym_5070) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ aux_lem_29283 hG aux_sym_8186 E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [aux_sym_6047.aux_eq_lem_4955, aux_sym_6047.Le] using
        aux_sym_5417 O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ aux_sym_10705 h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => aux_sym_10705 (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [aux_sym_6047.aux_eq_lem_4955, aux_sym_6047.Le] using hle⟩

end aux_sym_5167.aux_sym_7962.Cone
