import Proofs.WittVector.WittMvpolyPoly56

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem coeff_eq_of_prime_option_lem {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : aux_sym_8528.auxDef_4972 K n ζ} {R' : aux_sym_8528.auxDef_4972 K n (Option ζ)}
    (aux_sym_398 : ∀ (S : Type) [Field S] [Algebra K S] (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : aux_sym_3628 p (Option ζ) A) (y : aux_sym_3628 p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((aux_sym_3628.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [aux_eq_lem_16167, aux_sym_398, hc, map_mul, map_pow, map_pow, aux_eq_lem_16167]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [aux_sym_3628.map, hx, map_mul]

theorem aux_decl_485 (aux_sym_6476 : aux_sym_8528.wittMvpolyPrimeDef_3) : wittPrimeCoeffDef_10 := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', aux_sym_8921, -, aux_sym_398⟩ := (aux_sym_6476 p K n).2.2.2.2 k R hn hR
  refine ⟨R', aux_sym_8921, fun S _ _ x y => ?_⟩
  let u : aux_sym_3628 p (Option ζ) (aux_sym_8528.auxDef_4972 K n (Option ζ)) := aux_sym_3790 p (fun _ => n) K
  let v : aux_sym_3628 p ζ (aux_sym_8528.auxDef_4972 K n (Option ζ)) := fun w => u (some w)
  let u' : aux_sym_3628 p (Option ζ) (aux_sym_8528.auxDef_4972 K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : aux_sym_384 fun _ : Option ζ => n) := by
    simp [u, aux_sym_3790, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    coeff_eq_of_prime_option_lem aux_sym_398 u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : aux_sym_3628 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    witt_lem_63 (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [aux_eq_lem_16167]
    refine congrArg
        (fun f : aux_sym_8528.auxDef_4972 K n (Option ζ) →ₐ[K] S => f R') (aux_eq_lem_8218 fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (aux_sym_3628.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : aux_sym_8528.auxDef_4972 K n ζ →ₐ[K] S => f R) (aux_eq_lem_8218 fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact aux_lem_23598 z _
  rw [hx, key, map_mul, map_pow, map_pow, aux_eq_lem_16167, hy, hψ]

end aux_sym_4781.AuxNs6637
