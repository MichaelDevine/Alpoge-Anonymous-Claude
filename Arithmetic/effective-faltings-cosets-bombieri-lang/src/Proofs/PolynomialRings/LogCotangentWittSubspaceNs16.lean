module
public import Proofs.PolynomialRings.LogCotangentWittPrimeExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118

abbrev WittSubspaceNs16 (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def cardDef_44 (r t : ℕ) : ℕ := Fintype.card (WittSubspaceNs16 r t) - 1

theorem finrank_card_eq_lem_2 (r t : ℕ) : Fintype.card (WittSubspaceNs16 r t) = cardDef_44 r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (cardDef_44 r t + 1) ≃ WittSubspaceNs16 r t :=
  (Fintype.equivFinOfCardEq (finrank_card_eq_lem_2 r t)).symm

def absDef_584 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem polynomial_rings_eq_lem_5470 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : absDef_584 u none = 1 := rfl

theorem polynomial_rings_eq_lem_3378 {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    absDef_584 (u * s) ε = absDef_584 u ε * absDef_584 s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [absDef_584, mul_comm]

theorem polynomial_rings_eq_lem_4494 {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : absDef_584 (fun j => Units.map (f : R →* S) (u j)) ε = f (absDef_584 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [absDef_584]

theorem polynomial_rings_prop_lem_2024 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (absDef_584 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [absDef_584]

variable {T : PolynomialRingsNs1094 ρ} {t : ℕ}

structure PolynomialRingsNs66 (E : PolynomialRingsNs1118 T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.ArtinGaloisNs1088 R
  prop_fld_1938 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.ArtinGaloisNs1958 (E.proj (sec b R x)) b x.1
  prop_fld_1934 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  mvpoly_poly_eq_fld : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  prop_fld_78 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.ArtinGaloisNs1088 R) x, T.ArtinGaloisNs1958 Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  prop_fld_158 : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.ArtinGaloisNs1088 R) (x x' : Fin (r + 1) → R)
    (hx : T.ArtinGaloisNs1958 Q b x) (hx' : T.ArtinGaloisNs1958 Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.matrix_linear_iff_lem_538 hx⟩ - sec b' R ⟨x', T.matrix_linear_iff_lem_538 hx'⟩ = E.convexMeasureDef_208 (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * absDef_584 s ε
  prop_fld_1482 : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.ArtinGaloisNs1088 L) x, T.ArtinGaloisNs1958 Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : PolynomialRingsNs1118 T t}

def PolynomialRingsNs66.combinatorics_graph_eq_of_finrank_lem (D : E.PolynomialRingsNs66) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (cardDef_44 r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * absDef_584 u (index r t c).2.2

end PolynomialRingsNs1118
end Corollaries.LogCotangent
