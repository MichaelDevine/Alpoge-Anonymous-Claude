module
public import Proofs.WittSubspace.LogCotangentMvpolyPolyPred22
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsCoordsNs ArtinGaloisNs2792 Arithmetic2.V.PolynomialRingsNs496

namespace PolynomialRingsNs344
variable {t : ℕ}

theorem core_arithmetic_eq_lem_278 (D : Derivation ℚ (MvpolyPolyStruct318 t) (MvpolyPolyStruct318 t))
    (hD : ∀ a, (forms ℚ t).value_2 a 0 (mvpolyPolyDef_1408 t) D ∈ (algebraMap ℚ (MvpolyPolyStruct318 t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (mvpolyPolyDef_1408 t l) = algebraMap ℚ _ q * mvpolyPolyDef_1408 t l := by
  have zmodDef_48 : ∀ a, ∃ c : ℚ, D (mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t) = algebraMap ℚ _ c * mvpolyPolyDef_258 t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [mvpolyPolyDef_1408, artin_galois_eq_lem_8130] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (mvpolyPolyDef_258 t a).ne_zero, mul_one]
  rcases abs_exists_lem_192 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [mvpolyPolyDef_1408]⟩
  · obtain ⟨c, hc⟩ := zmodDef_48 a
    exact ⟨c, by simpa only [mvpolyPolyDef_1408, polynomial_rings_eq_lem_1220] using hc⟩
  · obtain ⟨c, hc⟩ := zmodDef_48 a
    refine ⟨-c, ?_⟩
    have h0 := (mvpolyPolyDef_258 t a).ne_zero
    simp only [mvpolyPolyDef_1408, polynomial_rings_eq_lem_5932]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem abs_ne_zero_lem_258 (l : Fin (t + t + 1)) : mvpolyPolyDef_1408 t l ≠ 0 := by
  rcases abs_exists_lem_192 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [mvpolyPolyDef_1408, (mvpolyPolyDef_258 t _).ne_zero]

end PolynomialRingsNs344

open PolynomialRingsNs344 in
theorem polynomial_rings_eq_lem_1170 (t : ℕ) : (forms ℚ t).IsMvpolyPolyPropPred22 0 (mvpolyPolyDef_1408 t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := core_arithmetic_eq_lem_278 D hD l
  obtain ⟨q, hq⟩ := core_arithmetic_eq_lem_278 D hD b
  have hb := abs_ne_zero_lem_258 (t := t) b
  have key : D (mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t b) =
      algebraMap ℚ _ (p - q) * (mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end Corollaries.LogCotangent
