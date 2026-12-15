module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54 IsMvpolyPolyLogHeightExistsPred)

theorem witt_subspace_eq_lem_3210 : IsWittSubspaceEqPred86 := by
  intro core_arithmetic_eq_lem_14920 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', IsPolyCoeffNatDegLePred6, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (core_arithmetic_eq_lem_14920 p K n).2.2.2.2 k R hn hR
  refine ⟨R', IsPolyCoeffNatDegLePred6, ?_⟩
  let u : ArtinGaloisNs1088 p (Option ζ) (MatrixLinearNs166 K n (Option ζ)) := threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K
  let Y : ArtinGaloisNs1088 p ζ (MatrixLinearNs166 K n (Option ζ)) := fun w => u (some w)
  let x' : ArtinGaloisNs1088 p (Option ζ) (MatrixLinearNs166 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : ConvexMeasureNs106 fun _ : Option ζ => n) := by
    simp [u, threeSiteGhzOrWittVar, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatrixLinearNs166 K n (Option ζ))) :=
      ((algebraMap (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ)))).comp
        (algebraMap K (MatrixLinearNs166 K n (Option ζ)))).toAlgebra
    let φ : MatrixLinearNs166 K n (Option ζ) →ₐ[K] FractionRing (MatrixLinearNs166 K n (Option ζ)) :=
      { algebraMap (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ))) h
    have e0 :
        (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' (some w) =
        ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none *
          ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [witt_eq_lem_238, matrix_linear_eq_of_mvpoly_poly_lem_12 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, witt_eq_lem_238]
  intro S _ _ x y
  let z : ArtinGaloisNs1088 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact witt_eq_lem_228 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [witt_eq_lem_238, map_mul, map_pow, map_pow, witt_eq_lem_238] at h1
  have e1 : ev K _ (ArtinGaloisNs1088.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatrixLinearNs166 K n (Option ζ) →ₐ[K] S => f R') (combinatorics_graph_eq_of_supp_zmod_lem_2 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (ArtinGaloisNs1088.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatrixLinearNs166 K n ζ →ₐ[K] S => f R) (combinatorics_graph_eq_of_supp_zmod_lem_2 fun w => hu (some w))
  have matrix_linear_eq_lem_9940 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ideal_eq_lem_354 z _
  rw [e1, e2, matrix_linear_eq_lem_9940] at h1
  exact h1

end Arithmetic2.V.WittSubspaceNs48
