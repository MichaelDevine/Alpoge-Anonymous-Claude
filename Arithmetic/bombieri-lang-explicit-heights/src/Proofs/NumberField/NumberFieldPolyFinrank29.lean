import Proofs.MvPolynomial.MvpolyComplexDerivNeZero
import Proofs.MvPolynomial.MvpolyComputableFinset5

namespace aux_sym_5167.AuxNs5782

open NumberField Module Height V.aux_sym_956

def zerosOf_2 {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List AuxNs44) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def numberFieldPolyFinrankDef_54 : Prop := ∃ f : (ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : AuxNs44) (G H : List AuxNs44) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N G, c • y ∈ zerosOf_2 θ N G) →
    (∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N H, c • y ∈ zerosOf_2 θ N H) →
    AuxNs5459.HyperbolicModuloInternal (zerosOf_2 θ N G \ {0}) (zerosOf_2 θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ zerosOf_2 t N G \ zerosOf_2 t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_5167.AuxNs5782
