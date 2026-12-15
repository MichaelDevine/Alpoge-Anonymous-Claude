module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1118

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} (X : PolynomialRingsNs1118 T t)

def IsWittPrimeExistsPred10 : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.ArtinGaloisNs1088 R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.ArtinGaloisNs1958 (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def IsMvpolyPolyExistsPred324 : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : PolynomialRingsNs1094 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.ArtinGaloisNs1088 R ≃+ T'.ArtinGaloisNs1088 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : PolynomialRingsNs1216 ρ') (h : ω.g = r' + 1), Homogeneous2 ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.ArtinGaloisNs1088 R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.ArtinGaloisNs1958 (0 : T'.ArtinGaloisNs1088 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.IsChart b) ∧ T'.IsMvpolyPolyPropPred142 o e fun a => ω.c (a.cast h.symm)

end PolynomialRingsNs1118
end Corollaries.LogCotangent
