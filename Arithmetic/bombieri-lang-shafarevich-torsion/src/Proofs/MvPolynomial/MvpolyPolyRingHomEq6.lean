module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.Dual MvPolynomial

namespace MvpolyPolyNs95

variable [Algebra aux_sym_7787 ℂ]

theorem alg_hom_eq_lem_324 (σ : ℂ ≃+* ℂ) (x : aux_sym_7787) :
    ∃ c : aux_sym_7787, algebraMap aux_sym_7787 ℂ c = σ (algebraMap aux_sym_7787 ℂ x) := by
  set z := σ (algebraMap aux_sym_7787 ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral aux_sym_7787 z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ aux_sym_7787 ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly aux_sym_7787 z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly aux_sym_7787 z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly aux_sym_7787 z) = 0 := minpoly.aeval aux_sym_7787 z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly aux_sym_7787 z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end MvpolyPolyNs95

public theorem aux_lem_599 : AuxNs4443 := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => MvpolyPolyNs95.alg_hom_eq_lem_324 (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => MvpolyPolyNs95.alg_hom_eq_lem_324 (τ r) (θ' j)
  have h_step_35907 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap aux_sym_7787 ℂ).injective
    have hsum : algebraMap aux_sym_7787 ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap aux_sym_7787 ℂ (θ j)) * algebraMap aux_sym_7787 ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) aux_sym_7787 := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) aux_sym_7787 →ₐ[aux_sym_7787] MvPolynomial (R × I) aux_sym_7787 :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id aux_sym_7787 _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_step_35907]
    simp
  have hY : AlgebraicIndependent aux_sym_7787 Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have aux_sym_5060 := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert aux_sym_5060 using 1
  ext a
  simp [Y, map_sum, hc]

end aux_sym_5167.aux_sym_6953.AuxNs108
