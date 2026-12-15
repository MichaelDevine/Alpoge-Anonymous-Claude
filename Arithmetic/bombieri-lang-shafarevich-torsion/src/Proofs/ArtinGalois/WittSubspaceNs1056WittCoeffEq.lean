import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (mvpolyPolyDef_18)

namespace ArtinGaloisNs2116

theorem witt_coeff_eq_of_mvpoly_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).toRingHom.comp (map (mvpolyPolyDef_18 p K m)) =
      (iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [mvpolyPolyDef_18, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [IsPolynomialRingsExistsPred102, iterateFrobenius_def, WittVector.constantCoeff_apply, matrixLinearDef_134]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem polynomial_rings_eq_of_prime_lem (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : ConvexMeasureNs106 (fun _ : ι => m + 1))
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, nsmul_eq_mul, Nat.cast_pow, core_arithmetic_eq_lem_15176, zero_add]
  field_simp
  ring

end ArtinGaloisNs2116

open ArtinGaloisNs2116 in
theorem artin_galois_eq_lem_1132 : ArtinGaloisNs2116 := by
  intro p _ K _ _ r m k ρ j hk
  let v : ConvexMeasureNs106 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := polynomial_rings_eq_of_prime_lem p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [witt_coeff_eq_of_mvpoly_lem_4]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
