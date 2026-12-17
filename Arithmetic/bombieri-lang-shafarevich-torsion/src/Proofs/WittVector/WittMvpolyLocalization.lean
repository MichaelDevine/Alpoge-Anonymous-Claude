module
public import Proofs.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210 auxDef_132)

theorem aux_lem_30010 : auxDef_950 := by
  intro aux_sym_6476 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', aux_sym_8921, -, aux_sym_398⟩ := (aux_sym_6476 p K n).2.2.2.2 k R hn hR
  refine ⟨R', aux_sym_8921, ?_⟩
  let u : aux_sym_3628 p (Option ζ) (AuxNs536 K n (Option ζ)) := aux_sym_3790 p (fun _ : Option ζ => n) K
  let Y : aux_sym_3628 p ζ (AuxNs536 K n (Option ζ)) := fun w => u (some w)
  let x' : aux_sym_3628 p (Option ζ) (AuxNs536 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : aux_sym_384 fun _ : Option ζ => n) := by
    simp [u, aux_sym_3790, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (AuxNs536 K n (Option ζ))) :=
      ((algebraMap (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ)))).comp
        (algebraMap K (AuxNs536 K n (Option ζ)))).toAlgebra
    let φ : AuxNs536 K n (Option ζ) →ₐ[K] FractionRing (AuxNs536 K n (Option ζ)) :=
      { algebraMap (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ))) h
    have e0 :
        (aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' (some w) =
        aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none *
          aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (x' none) *
          WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [aux_eq_lem_16167, aux_sym_398 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, aux_eq_lem_16167]
  intro S _ _ x y
  let z : aux_sym_3628 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact witt_lem_63 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [aux_eq_lem_16167, map_mul, map_pow, map_pow, aux_eq_lem_16167] at h1
  have e1 : ev K _ (aux_sym_3628.map (ψ : AuxNs536 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : AuxNs536 K n (Option ζ) →ₐ[K] S => f R') (aux_eq_lem_8218 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (aux_sym_3628.map (ψ : AuxNs536 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : AuxNs536 K n ζ →ₐ[K] S => f R) (aux_eq_lem_8218 fun w => hu (some w))
  have aux_sym_7858 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact aux_lem_23598 z _
  rw [e1, e2, aux_sym_7858] at h1
  exact h1

end aux_sym_5167.V.AuxNs272
