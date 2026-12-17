import Proofs.Derivation.DerivationMatrixDetDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix aux_sym_6671.aux_sym_4504
open aux_sym_7836 (AuxNs4060)

section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) (Λ : aux_sym_5566.AuxStruct24 l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def aux_sym_7723 (t : Fin m → R) : Prop := AuxNs4262 p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def aux_sym_9593 (η : R →+* S) (h : R) : Prop := AuxNs4262 p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def aux_sym_9507 (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def aux_sym_9807 (a : AuxStruct76 n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def aux_sym_11009 {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def idealRingHomPrimeDef_3 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → aux_sym_7723 p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ aux_sym_9612 p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, aux_sym_9593 p η h →
    aux_sym_7723 p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def auxDef_4789 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : AuxNs4060 n l) (_ : Fin l → ℤ) (_ : aux_sym_5566.AuxStruct24 l) {R S : Type} [CommRing R] [CommRing S],
    AuxStruct76 n m R → AuxStruct76 n m S → (R →+* S) → Prop) : Prop := auxDef_4276 fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : AuxStruct76 _ m R) (b : AuxStruct76 _ m S) η, AuxNs4585 p H Λ a → aux_sym_9807 H μ Λ a → aux_sym_7723 p a.t → Q p H μ Λ a b η
def auxDef_10730 : Prop := auxDef_4789 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.AuxNs149 p H μ Λ → aux_sym_9593 p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : aux_sym_5046 _ R,
    p ^ (c + (∑ i, I i) / e) • aux_sym_3864 H a (aux_sym_133 I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, aux_sym_9507 η (b.φ (b.t i))) → (∀ i j, aux_sym_9507 η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', AuxStruct76.AuxNs149 p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ aux_sym_7528 p H b φ' (.id S) (G.map η))
def detIdealLocalRingDef_2 : Prop := auxDef_4789 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, AuxNs4585 p H Λ b → aux_sym_9807 H μ Λ b → aux_sym_7723 p b.t → auxDef_3608 H Λ g → AuxNs6441 H μ g →
  (∀ i, derivationRingHomSumDef H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def auxDef_11640 : Prop := auxDef_10235 fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : AuxStruct76 _ m' A) (η : R →+* A) g G, b.AuxNs149 p H μ Λ →
    (∀ i, derivationRingHomSumDef H b a (b.d i) (.id A) η g) → aux_sym_7528 p H a b.φ η G → AuxNs4985 b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      AuxNs4262 p B → Lift p ψ → aux_sym_7528 p H b ψ x G₁ → aux_sym_7528 p H a ψ (x.comp η) G₂ → AuxNs4985 ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → aux_sym_7528 p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, AuxNs4262 p A → Lift p φ → aux_sym_7528 p H a φ x G → aux_sym_1456 p H μ Λ G' → auxDef_3608 H Λ g → AuxNs6441 H μ g → AuxNs4985 φ G' G g →
    (AuxNs6441 H μ G ↔ AuxNs6441 H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ aux_decl_814 H μ G' - w * x (aux_decl_814 H μ a.G)) ∧
  (AuxNs6441 H μ a.G → IsUnit (aux_decl_814 H μ a.G)) ∧
  (IsUnit (aux_decl_814 H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, aux_sym_7528 p H a φ (.id R) G ∧ AuxNs6441 H μ G)
def auxDef_4329 : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → AuxNs4262 p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ aux_sym_11009 ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    AuxNs4262 p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → aux_sym_11009 ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end aux_sym_6671.aux_sym_6522
