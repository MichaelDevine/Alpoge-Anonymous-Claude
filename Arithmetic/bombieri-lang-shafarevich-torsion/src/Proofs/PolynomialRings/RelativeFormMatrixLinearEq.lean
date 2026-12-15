module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Dual MvPolynomial

namespace PolynomialRingsNs2330

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem matrix_linear_eq_lem_11204 (σ : ℂ ≃+* ℂ) (x : ArtinGaloisStruct462) :
    ∃ c : ArtinGaloisStruct462, algebraMap ArtinGaloisStruct462 ℂ c = σ (algebraMap ArtinGaloisStruct462 ℂ x) := by
  set z := σ (algebraMap ArtinGaloisStruct462 ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral ArtinGaloisStruct462 z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ ArtinGaloisStruct462 ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly ArtinGaloisStruct462 z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly ArtinGaloisStruct462 z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462 (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly ArtinGaloisStruct462 z) = 0 := minpoly.aeval ArtinGaloisStruct462 z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly ArtinGaloisStruct462 z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end PolynomialRingsNs2330

public theorem sum_eq_lem_66 : ArtinGaloisNs2066 := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => PolynomialRingsNs2330.matrix_linear_eq_lem_11204 (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => PolynomialRingsNs2330.matrix_linear_eq_lem_11204 (τ r) (θ' j)
  have h_sum_hyp_218 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap ArtinGaloisStruct462 ℂ).injective
    have hsum : algebraMap ArtinGaloisStruct462 ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * algebraMap ArtinGaloisStruct462 ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) ArtinGaloisStruct462 := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] MvPolynomial (R × I) ArtinGaloisStruct462 :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id ArtinGaloisStruct462 _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_sum_hyp_218]
    simp
  have hY : AlgebraicIndependent ArtinGaloisStruct462 Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have mvpoly_poly_coeff_eq_lem_106 := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert mvpoly_poly_coeff_eq_lem_106 using 1
  ext a
  simp [Y, map_sum, hc]

end Arithmetic2.AbelianHeights.RelativeForm
