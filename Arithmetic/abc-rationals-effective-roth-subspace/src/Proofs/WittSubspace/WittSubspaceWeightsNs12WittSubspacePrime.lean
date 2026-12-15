import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePred14

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_prop_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ} {R' : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ)}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : ArtinGaloisNs1088 p (Option ζ) A) (y : ArtinGaloisNs1088 p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((ArtinGaloisNs1088.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [witt_eq_lem_238, matrix_linear_eq_of_mvpoly_poly_lem_12, hc, map_mul, map_pow, map_pow, witt_eq_lem_238]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [ArtinGaloisNs1088.map, hx, map_mul]

theorem wittSubspaceDef_112 (core_arithmetic_eq_lem_14920 : WittSubspaceNs940.IsWittMvpolyPolyEqPred) : IsWittPrimeCoeffExistsPred6 := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', IsPolyCoeffNatDegLePred6, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (core_arithmetic_eq_lem_14920 p K n).2.2.2.2 k R hn hR
  refine ⟨R', IsPolyCoeffNatDegLePred6, fun S _ _ x y => ?_⟩
  let u : ArtinGaloisNs1088 p (Option ζ) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ)) := threeSiteGhzOrWittVar p (fun _ => n) K
  let v : ArtinGaloisNs1088 p ζ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ)) := fun w => u (some w)
  let u' : ArtinGaloisNs1088 p (Option ζ) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : ConvexMeasureNs106 fun _ : Option ζ => n) := by
    simp [u, threeSiteGhzOrWittVar, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    witt_subspace_prop_of_prime_coeff_lem matrix_linear_eq_of_mvpoly_poly_lem_12 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : ArtinGaloisNs1088 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    witt_eq_lem_228 (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [witt_eq_lem_238]
    refine congrArg
        (fun f : WittSubspaceNs940.WittMvpolyPolyStruct12 K n (Option ζ) →ₐ[K] S => f R') (combinatorics_graph_eq_of_supp_zmod_lem_2 fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (ArtinGaloisNs1088.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ζ →ₐ[K] S => f R) (combinatorics_graph_eq_of_supp_zmod_lem_2 fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ideal_eq_lem_354 z _
  rw [hx, key, map_mul, map_pow, map_pow, witt_eq_lem_238, hy, hψ]

end ExplicitBounds.WittSubspaceWeightsNs12
