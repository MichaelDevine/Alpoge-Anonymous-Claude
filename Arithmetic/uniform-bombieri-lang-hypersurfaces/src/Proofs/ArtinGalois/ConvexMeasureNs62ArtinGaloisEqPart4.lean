module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.AbelianHeights.CorollariesAbelianHeights182

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open AbcStatement UpperHalfPlane
open scoped MatrixGroups

private lemma artin_galois_eq_lem_5712 {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : IsMvpolyPolyInfPlaceExistsPred4 F M W p κ ζ) :
    discrMatrixDef P.τ = κ (algebraMap F M (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_hyp_55418 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [abelian_heights_eq_lem_1470 core_arithmetic_eq_lem_20694.2.2.2.1 _ h_step_hyp_55418 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem GaloisPrimeStruct {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = discrMatrixDef τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : IsMvpolyPolyInfPlaceExistsPred4 L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ jInv W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have h_le_hyp_6852 : jInv (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [jInv, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, h_step_hyp_48996, iN, iA, tensorLiouvilleDef_188, h_mem_hyp_3874, κ, ζ, CoreArithmeticNs2910, e, τ', h_prod_ne_zero_hyp_6, -, hζ, hκ, -, he, h_step_hyp_7594, hcyc, -⟩ :=
    core_arithmetic_eq_lem_19910 L _ _ ι p hΔ hΔ hp
  let P : IsMvpolyPolyInfPlaceExistsPred4 L M (CoreArithmeticNs2910 0) p κ ζ :=
    { e := e 0
      inj_eq_lem_460 := (he 0).1
      prop_fld_1518 := (he 0).2
      τ := τ' 0
      lattice := h_step_hyp_7594 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have h_le_hyp_10234 : (CoreArithmeticNs2910 0).Δ ≠ 0 := by rw [h_prod_ne_zero_hyp_6]; exact hΔ
  have h_step_hyp_2880 : discrMatrixDef τ = discrMatrixDef P.τ := by
    rw [artin_galois_eq_lem_5712 h_le_hyp_10234 P, h_prod_ne_zero_hyp_6, h_le_hyp_6852, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (core_arithmetic_eq_lem_20694.1.2 τ P.τ).1 h_step_hyp_2880
  exact ⟨M, h_step_hyp_48996, iN, iA, tensorLiouvilleDef_188, h_mem_hyp_3874, κ, ζ, CoreArithmeticNs2910 0, P, γ, hκ, hζ, h_le_hyp_10234, by rw [h_prod_ne_zero_hyp_6]; exact h_le_hyp_6852, hγ.symm⟩

end Corollaries.ConvexMeasureNs62
