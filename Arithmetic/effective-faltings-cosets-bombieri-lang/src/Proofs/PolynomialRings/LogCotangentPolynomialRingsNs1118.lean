module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1094

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure PolynomialRingsNs1118 (T : PolynomialRingsNs1094 ρ) (t : ℕ) : Type 1 where
  ArtinGaloisNs1088 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (ArtinGaloisNs1088 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → ArtinGaloisNs1088 R →+ ArtinGaloisNs1088 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : ArtinGaloisNs1088 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : ArtinGaloisNs1088 R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], ArtinGaloisNs1088 R →+ T.ArtinGaloisNs1088 R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : ArtinGaloisNs1088 R),
    proj (map f P) = T.map f (proj P)
  convexMeasureDef_208 : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ ArtinGaloisNs1088 R
  prop_fld_874 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (convexMeasureDef_208 (.ofMul u)) = convexMeasureDef_208 (.ofMul fun j => Units.map (f : R →* S) (u j))
  inj_eq_fld : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (convexMeasureDef_208 (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : ArtinGaloisNs1088 R), proj P = 0 ↔ ∃ u, convexMeasureDef_208 u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.ArtinGaloisNs1088 R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : ArtinGaloisNs1088 (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] PolynomialRingsNs1118.group

def MvpolyPolyStruct130 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (T : PolynomialRingsNs1094 ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e →
    ∀ (ω : PolynomialRingsNs1216 ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.IsChart b) →
      T.IsMvpolyPolyPropPred142 o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.PolynomialRingsNs1508, ω.IsMvpolyPolySumExistsPred ∧ ω.Closed2 ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.ArtinGaloisNs1088 L ≃+ G.CoreArithmeticNs62 L, ∀ P x, (e P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x

def PolynomialRingsNs1410 : Prop := PolynomialRingsNs1744 → PolynomialRingsNs1470 → PolynomialRingsNs1918 → MvpolyPolyStruct130

def MvpolyPolyStruct394 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : PolynomialRingsNs1094 ρ, (∀ j, T.IsChart j) → ∀ (t : ℕ) (X : PolynomialRingsNs1118 T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : PolynomialRingsNs1094 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.ArtinGaloisNs1088 R ≃+ T'.ArtinGaloisNs1088 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : PolynomialRingsNs1216 ρ') (h : ω.g = r' + 1), Homogeneous2 ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.ArtinGaloisNs1088 R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.ArtinGaloisNs1958 (0 : T'.ArtinGaloisNs1088 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.IsChart b) ∧ T'.IsMvpolyPolyPropPred142 o e fun a => ω.c (a.cast h.symm)

def MatrixLinearNs1984 : Prop := PolynomialRingsNs1744 → MvpolyPolyStruct394

end Corollaries.LogCotangent
