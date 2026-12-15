import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs2686

open IntermediateField

noncomputable section

theorem artin_galois_le_lem_3228 (u v : ℂ) (hu : IsAlgebraic ℚ u) (core_arithmetic_eq_lem_15176 : IsAlgebraic ℚ v) :
    AbelianHeightsNs446.affineHeight (u * v) ≤ AbelianHeightsNs446.affineHeight u + AbelianHeightsNs446.affineHeight v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp core_arithmetic_eq_lem_15176
  have h_mem_hyp_42 : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin h_mem_hyp_42
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : AbelianHeightsNs446.affineHeight u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    AbelianHeightsNs446.G.WittSubspaceNs576.log_height_finrank_eq_lem_32 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : AbelianHeightsNs446.affineHeight v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    AbelianHeightsNs446.G.WittSubspaceNs576.log_height_finrank_eq_lem_32 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : AbelianHeightsNs446.affineHeight (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    AbelianHeightsNs446.G.WittSubspaceNs576.log_height_finrank_eq_lem_32 (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs2686

namespace TensorLiouvilleNs66.PolynomialRingsNs1996

theorem artin_galois_eq_lem_2190 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsArtinGaloisLePred190 :=
  fun u v hu core_arithmetic_eq_lem_15176 => TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs2686.artin_galois_le_lem_3228 u v hu core_arithmetic_eq_lem_15176

end TensorLiouvilleNs66.PolynomialRingsNs1996
