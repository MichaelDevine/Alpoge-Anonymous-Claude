import Proofs.MatrixLinear.AMatrixLinearLePart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

theorem coeff_eq_of_mvpoly_poly_lem_152 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (ArtinGaloisFramesNs r) ℤ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (Int.castRingHom K) f) =
      ((aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, IsPolynomialRingsExistsPred102, matrixLinearDef_134, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def primeDef_2 (m : ℕ) (j : Fin 7) : ConvexMeasureNs106 (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem artin_galois_eq_of_prime_lem_130 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    deg_ne_lem p (1 : Fin 7 → ℝ) (Finsupp.single (primeDef_2 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, primeDef_2, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem artin_galois_eq_lem_1132 : ArtinGaloisNs2116 := by
  intro p _ r m k j hk
  haveI : CharP (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  let v := primeDef_2 m j
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_of_prime_lem_130 p m j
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
  · rw [coeff_eq_of_mvpoly_poly_lem_152]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

end Arithmetic2.A
