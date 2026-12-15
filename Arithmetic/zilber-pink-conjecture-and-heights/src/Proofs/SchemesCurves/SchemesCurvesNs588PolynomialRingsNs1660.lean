import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix PureShimura.CoreArithmeticNs1734
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def PolynomialRingsNs1660 (t : Fin m → R) : Prop := MatrixLinearNs1720 p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def PolynomialRingsNs2010 (η : R →+* S) (h : R) : Prop := MatrixLinearNs1720 p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def WittSubspaceNs1056 (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def coreArithmeticDef_2592 (a : CoreArithmeticNs812 n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def CoreArithmeticNs4008 {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def IsIdealPrimeInjExistsPred2 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → PolynomialRingsNs1660 p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ SchemesCurvesNs856 p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, PolynomialRingsNs2010 p η h →
    PolynomialRingsNs1660 p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def IsArtinGaloisLePred52 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : ArtinGaloisNs1828 n l) (_ : Fin l → ℤ) (_ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R S : Type} [CommRing R] [CommRing S],
    CoreArithmeticNs812 n m R → CoreArithmeticNs812 n m S → (R →+* S) → Prop) : Prop := MatrixLinearStruct116 fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : CoreArithmeticNs812 _ m R) (b : CoreArithmeticNs812 _ m S) η, CoreArithmeticNs2678 p H Λ a → coreArithmeticDef_2592 H μ Λ a → PolynomialRingsNs1660 p a.t → Q p H μ Λ a b η
def IsMatrixExistsPred210 : Prop := IsArtinGaloisLePred52 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.ConvexMeasureSitesNs2 p H μ Λ → PolynomialRingsNs2010 p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : CoreArithmeticNs1920 _ R,
    p ^ (c + (∑ i, I i) / e) • mvpoly_poly_ideal_eq_zero_lem_10 H a (abs_sum_exists_of_deg_lem I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, WittSubspaceNs1056 η (b.φ (b.t i))) → (∀ i j, WittSubspaceNs1056 η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', CoreArithmeticNs812.ConvexMeasureSitesNs2 p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ CoreArithmeticNs2796 p H b φ' (.id S) (G.map η))
def IsIdealDetExistsPred2 : Prop := IsArtinGaloisLePred52 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, CoreArithmeticNs2678 p H Λ b → coreArithmeticDef_2592 H μ Λ b → PolynomialRingsNs1660 p b.t → IsArtinGaloisNeZeroPred6 H Λ g → CoreArithmeticNs3732 H μ g →
  (∀ i, IsSumEqPred30 H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def IsAbelianHeightsEqPred958 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : CoreArithmeticNs812 _ m' A) (η : R →+* A) g G, b.ConvexMeasureSitesNs2 p H μ Λ →
    (∀ i, IsSumEqPred30 H b a (b.d i) (.id A) η g) → CoreArithmeticNs2796 p H a b.φ η G → ConvexMeasureCellNs6 b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      MatrixLinearNs1720 p B → Lift p ψ → CoreArithmeticNs2796 p H b ψ x G₁ → CoreArithmeticNs2796 p H a ψ (x.comp η) G₂ → ConvexMeasureCellNs6 ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → CoreArithmeticNs2796 p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, MatrixLinearNs1720 p A → Lift p φ → CoreArithmeticNs2796 p H a φ x G → coreArithmeticDef_382 p H μ Λ G' → IsArtinGaloisNeZeroPred6 H Λ g → CoreArithmeticNs3732 H μ g → ConvexMeasureCellNs6 φ G' G g →
    (CoreArithmeticNs3732 H μ G ↔ CoreArithmeticNs3732 H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ artin_galois_exists_of_poly_lem H μ G' - w * x (artin_galois_exists_of_poly_lem H μ a.G)) ∧
  (CoreArithmeticNs3732 H μ a.G → IsUnit (artin_galois_exists_of_poly_lem H μ a.G)) ∧
  (IsUnit (artin_galois_exists_of_poly_lem H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, CoreArithmeticNs2796 p H a φ (.id R) G ∧ CoreArithmeticNs3732 H μ G)
def IsMatrixEventuallyPred2 : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → MatrixLinearNs1720 p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ CoreArithmeticNs4008 ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    MatrixLinearNs1720 p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → CoreArithmeticNs4008 ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end PureShimura.SchemesCurvesNs588
