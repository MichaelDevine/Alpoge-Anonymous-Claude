module
public import Proofs.WittSubspace.CurveReductionMvpolyPolyInf
public import Proofs.PolynomialRings.CurveReductionRelationsWittSubspaceNs516
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs752
import all Proofs.WittSubspace.CurveReductionWittSubspaceNs752

@[expose] public section

noncomputable section

open PlacedTensorLiouville NumberField Module AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

namespace Arithmetic2.CurveReduction

section WittSubspaceWeightsNs4
variable {A φ : Type} [CommRing A]

def WittSubspaceNs182 (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : ArtinGaloisNs1010 p A, ∃ Φ : PrimePrimeStruct2 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ wittSubmoduleWittDef_2 p (Z f) (k * p), Φ = IsWittSubspaceLtPred p (β f) ^ p * r

theorem WittSubspaceNs182.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : WittSubspaceNs182 k Z β) (hk : k ≤ k') :
    WittSubspaceNs182 k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, h_step_hyp_7622, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, h_step_hyp_7622, fun f => ?_⟩
  obtain ⟨r, hr, h_eq_hyp_8904⟩ := hΦ f
  exact ⟨r, submodule_le_lem_70 le_rfl (Nat.mul_le_mul_right p hk) hr, h_eq_hyp_8904⟩

private def mvpolyPolyWittDef_12 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred I x) : ArtinGaloisNs1010 p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem mvpoly_poly_eq_of_witt_lem_8 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred I x) (l : ι) :
    mvpolyPolyWittDef_12 x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [mvpolyPolyWittDef_12]

theorem WittSubspaceNs182.witt_subspace_prop_of_mvpoly_poly_lem_298 {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : WittSubspaceNs182 k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (IsConvexMeasureExistsPred82 : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    IsPrimeCoeffMvpolyExistsPred I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, h_step_hyp_7622, hΦ⟩ := h p hp (mvpolyPolyWittDef_12 x₀ hx₀)
  choose r hr h_eq_hyp_8904 using hΦ
  have hrep : ∀ f, WittSubspaceNs752 p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := witt_subspace_prop_lem_32 (IsConvexMeasureExistsPred82 f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR h_step_hyp_38272 using hrep
  have key : ∀ x (hx : IsInfPlaceFinPlaceMvpolyEqZeroPred I x) f, mvpolyPolyDef_66 p z β R x f = Φ (mvpolyPolyWittDef_12 x hx) := by
    intro x hx f
    rw [h_eq_hyp_8904 f]
    simp only [mvpolyPolyDef_66, Pi.mul_apply, Pi.pow_apply, submodule_coeff_eq_lem, h_step_hyp_38272 f, mvpoly_poly_eq_of_witt_lem_8]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact h_step_hyp_7622

end WittSubspaceWeightsNs4

end Arithmetic2.CurveReduction
