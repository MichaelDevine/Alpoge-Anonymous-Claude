import Proofs.ArtinGalois.ConeIdeal2
import Proofs.MatrixLinear.PolynomialRingsNs966MatrixLinear320

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
open Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334 (witt_subspace_prop_lem_806 artin_galois_prop_lem_2760)

theorem matrix_linear_eq_lem_7328 : IsCoreArithmeticEqPred598 := by
  intro present dual ext pole G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg model s n m N r X e t hs he ht hm f hfe diff_on_diff_exists_lem_8 O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, sumDef_588⟩ := present.wittPrimeDef X hs
  have h₁ : s ≤ G (G s) := hG.core_arithmetic_le_lem_262 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := artin_galois_le_lem_2676 hG s
  obtain ⟨hP, hD⟩ := CoreArithmeticNs2252.artin_galois_prop_lem_1898 h₀ hx top hT (s := G (G s)) ⟨sumDef_588.1.trans h₂, fun b => artin_galois_prop_lem_3028 h₂ (sumDef_588.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => artin_galois_prop_lem_3028 (hL.le (i := 2) h₂ (by norm_num)) (sumDef_588.2 _)⟩, by simp [CoreArithmeticNs2252.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have coreArithmeticDef_1336 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : ArtinGaloisNs758 := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := matrix_linear_prop_lem_320 dual ext pole hG witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le (witt_subspace_prop_lem_806 witt_subspace_eq_of_mvpoly_poly_lem_350 E (he.2 i))) (inv_ne_zero coreArithmeticDef_1336) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ artin_galois_prop_lem_2760 hG witt_subspace_eq_of_mvpoly_poly_lem_350 E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [CoreArithmeticNs2252.matrix_det_le_lem_14, CoreArithmeticNs2252.Le] using
        diff_on_diff_exists_lem_8 O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ artin_galois_prop_lem_3028 h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => artin_galois_prop_lem_3028 (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [CoreArithmeticNs2252.matrix_det_le_lem_14, CoreArithmeticNs2252.Le] using hle⟩

end Arithmetic2.MilnorWood.Cone
