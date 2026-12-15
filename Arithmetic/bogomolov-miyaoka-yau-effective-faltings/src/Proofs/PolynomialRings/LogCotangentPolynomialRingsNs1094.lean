module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure PolynomialRingsNs1094 (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  ArtinGaloisNs1088 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (ArtinGaloisNs1088 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → ArtinGaloisNs1088 R →+ ArtinGaloisNs1088 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : ArtinGaloisNs1088 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : ArtinGaloisNs1088 R), map f' (map f P) = map (f'.comp f) P
  IsChart : Fin (r + 1) → Prop
  ArtinGaloisNs1958 : ∀ {R : Type} [CommRing R] [Algebra k R], ArtinGaloisNs1088 R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  matrix_linear_iff_lem_538 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : ArtinGaloisNs1088 R} {j x}, ArtinGaloisNs1958 P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  schemes_curves_mem_lem_198 : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : ArtinGaloisNs1088 R} {j x}, ArtinGaloisNs1958 P j x → IsChart j
  schemes_curves_exists_lem_120 : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, IsChart j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : ArtinGaloisNs1088 R, ArtinGaloisNs1958 P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : ArtinGaloisNs1088 R} {j x}, ArtinGaloisNs1958 P j x → ArtinGaloisNs1958 Q j x → P = Q
  prop_fld_2234 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : ArtinGaloisNs1088 R} {i j x y}, ArtinGaloisNs1958 P j x → ArtinGaloisNs1958 P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : ArtinGaloisNs1088 R} {i j x} {u : R}, IsChart i → ArtinGaloisNs1958 P j x → u * x i = 1 →
    ArtinGaloisNs1958 P i (u • x)
  abelian_heights_iff_lem_144 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : ArtinGaloisNs1088 R} {j x},
    ArtinGaloisNs1958 P j x → ArtinGaloisNs1958 (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : ArtinGaloisNs1088 L), ∃ j x, ArtinGaloisNs1958 P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : ArtinGaloisNs1088 R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, ArtinGaloisNs1958 (map f P) j y) ↔ I.map f = ⊤

attribute [instance] PolynomialRingsNs1094.group

namespace PolynomialRingsNs1094
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

def IsMvpolyPolyPropPred142 (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.ArtinGaloisNs1088 (DualNumber R)),
    T.ArtinGaloisNs1958 P b (fun l => inl (x l) + inr (y l)) → T.ArtinGaloisNs1958 Q b (fun l => inl (x l)) →
    T.ArtinGaloisNs1958 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def PolynomialRingsStruct366 (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.ArtinGaloisNs1088 (DualNumber R)),
    T.ArtinGaloisNs1958 P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.ArtinGaloisNs1958 Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.ArtinGaloisNs1958 (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def ConvexMeasureNs74 {L : Type} [Field L] [Algebra k L] (P : T.ArtinGaloisNs1088 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.ArtinGaloisNs1958 P j ((x j)⁻¹ • x)
end PolynomialRingsNs1094

def PolynomialRingsNs1744 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialRingsNs1094 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e → T.PolynomialRingsStruct366 o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.IsMvpolyPolyPropPred142 o e c

def PolynomialRingsNs1470 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialRingsNs1094 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e → T.PolynomialRingsStruct366 o e → T.IsMvpolyPolyPropPred142 o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.IsChart b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def PolynomialRingsNs1918 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialRingsNs1094 ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.ArtinGaloisNs1088 L) x y, T.ConvexMeasureNs74 P x → T.ConvexMeasureNs74 Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.ConvexMeasureNs74 (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def WittSubspaceNs72 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : PolynomialRingsNs1094 ρ, (∀ j, T.IsChart j) → ∃ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred ∧ ω.Closed2 ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.ArtinGaloisNs1088 L ≃+ G.CoreArithmeticNs62 L, ∀ P x, (e P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x

def PolynomialRingsNs738 : Prop := PolynomialRingsNs1744 → PolynomialRingsNs1470 → PolynomialRingsNs1918 → WittSubspaceNs72

end Corollaries.LogCotangent
