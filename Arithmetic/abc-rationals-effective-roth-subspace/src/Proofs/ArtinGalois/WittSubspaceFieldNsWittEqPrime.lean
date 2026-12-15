import Proofs.ArtinGalois.WittSubspaceFieldNsWittMatrix28

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

theorem witt_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def coeffDef_42 {κ : Type} (m : ℕ) (l : κ) : ConvexMeasureNs106 fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem artin_galois_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    deg_ne_lem p (1 : κ → ℝ) (Finsupp.single (coeffDef_42 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, coeffDef_42, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem witt_eq_of_mvpoly_lem_18 (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι × κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (map ((iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => threeSiteGhzOrWittVar p (fun _ : ι × κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  haveI : CharP (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : ι × κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp
      ((map ((iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × κ => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, witt_eq_of_prime_lem_10, iterateFrobenius_def, IsPolynomialRingsExistsPred102, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem artin_galois_eq_lem_9094 : IsWittMatrixPrimeLePred2 := by
  intro N q d t u p _ R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x i hk
  let v := coeffDef_42 (coreArithmeticDef_1244 N q t) (x, i)
  have hsupp : (X v ^ p ^ coreArithmeticDef_1244 N q t :
      CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1).support =
      {Finsupp.single v (p ^ coreArithmeticDef_1244 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_of_prime_lem_40 p (coreArithmeticDef_1244 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ coreArithmeticDef_1244 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [witt_eq_of_mvpoly_lem_18]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
