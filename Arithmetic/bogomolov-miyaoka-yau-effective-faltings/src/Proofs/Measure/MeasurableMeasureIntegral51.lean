import Proofs.Scheme.SchemeIntermediateFieldNumberField30
import Proofs.General.AuxDefs35

noncomputable section
namespace aux_sym_5167.AuxNs2369
namespace AuxNs409
open Module NumberField MvPolynomial KaehlerDifferential Height IntermediateField Filter MeasureTheory
open scoped ENNReal

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def derivationAevalDef_5 {n : ℕ} (x : Fin (n + 1) → B) (δ : Derivation A B B) : Prop :=
  ∃ P : Algebra.Presentation A B (Fin (n + 1)) (Fin n), P.val = x ∧
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith_2 P.relation p)

def AuxNs48 {E L : Type} [Field E] [Field L] [Algebra E L] (t : A →+* E) (ρ : B →+* L) : Prop :=
  ρ.comp (algebraMap A B) = (algebraMap E L).comp t ∧ adjoin E (Set.range ρ) = ⊤

variable (A) in
def auxDef_8461 (u w : B) (N : ℕ) : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] (t : A →+* E) (ρ : B →+* L),
  AuxNs48 t ρ → ρ w ≠ 0 → FiniteDimensional E⟮ρ u⟯ L ∧ finrank E⟮ρ u⟯ L ≤ N

variable (B) in
def auxDef_12003 (g : A) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L],
  Algebra.Transcendental K L → {t : A →+* K | t g ≠ 0 ∧ ∃ ρ : B →+* L, AuxNs48 t ρ}.Finite

end

def derivationDef_111 (P : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B], Derivation A B B → Prop) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B), P δ

def derivationAevalDef_3 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith_2 P.relation p)

def derivationDef_31 : Prop := derivationDef_111 fun {A B} _ _ _ δ => ∀ (δ' : Derivation A B B) (n : ℕ) (x : Fin (n + 1) → B),
  derivationAevalDef_5 x δ → derivationAevalDef_5 x δ' → ∃ a : B, δ' = a • δ

def AuxNs3020 : Prop := derivationDef_111 fun {_ B} _ _ _ δ => ∀ (n : ℕ) (x : Fin (n + 1) → B) (b : B), derivationAevalDef_5 x δ →
  derivationAevalDef_5 (Fin.snoc (α := fun _ => B) x b) δ

def auxDef_14016 : Prop := derivationDef_111 fun {_ B} _ _ _ δ => ∀ (n : ℕ) (x : Fin (n + 1) → B)
    (e : Equiv.Perm (Fin (n + 1))),
  derivationAevalDef_5 x δ → derivationAevalDef_5 (x ∘ e) δ ∨ derivationAevalDef_5 (x ∘ e) (-δ)

def AuxNs1834 : Prop := derivationDef_111 fun {A B} _ _ _ δ => IsDualising2 δ → ∀ (M : Type) [AddCommGroup M] [Module A M]
  [Module B M] [IsScalarTower A B M] (d : Derivation A B M) (u f : B), δ u • d f = δ f • d u

def AuxNs257 : Prop := derivationDef_111 fun {A B} _ _ _ δ => IsDualising2 δ → ∀ (k : Type) [Field k] [Algebra A k]
    [Algebra B k]
  [IsScalarTower A B k], (∀ b, algebraMap B k (δ b) = 0) → ∃ (d d' : Derivation A B k) (u f : B),
    d u * d' f ≠ d f * d' u

def AuxNs332 : Prop := ∀ (A B k : Type) [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k] [Algebra B k]
  [IsScalarTower A B k], RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap A B) →
    ∀ (d d' : Derivation A B k) (u f : B), d u * d' f = d f * d' u

def idealLocalizationDef : Prop := derivationDef_111 fun {A B} _ _ _ δ => IsDualising2 δ → ∀ p : Ideal B, p.IsPrime → (∃ b, δ b ∉ p) →
  ∃ r ∉ p, Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r)

def aux_sym_7744 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  Algebra.IsStandardSmoothOfRelativeDimension 1 A B →
    ∃ δ : Derivation A B B, IsDualising2 δ ∧ Ideal.span (Set.range δ) = ⊤

def AuxNs4564 : Prop := derivationDef_111 fun {A B} _ _ _ δ => Algebra.FiniteType A B → auxDef_4549 δ →
  ∃ (n : ℕ) (u : Fin n → B), (∀ l, u l ∈ Ideal.span (Set.range δ)) ∧
    Ideal.span (Set.range fun l => δ (u l)) = Ideal.span (Set.range δ)

def finrankRingHomDef : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S], Algebra.FiniteType R S →
  Algebra.QuasiFinite R S → ∃ N, ∀ (M L : Type) [Field M] [Field L] [Algebra M L] (t : R →+* M) (ρ : S →+* L),
    AuxNs48 t ρ → FiniteDimensional M L ∧ finrank M L ≤ N

def auxDef_13200 : Prop := derivationDef_111 fun {A _} _ _ _ δ => IsDualising2 δ → ∀ u, ∃ N, auxDef_8461 A u (δ u) N

def idealDef_31 : Prop := ∀ (k B : Type) [Field k] [CommRing B] [Algebra k B],
  Algebra.IsStandardSmoothOfRelativeDimension 1 k B → ∀ (p : Ideal B) [p.IsPrime], IsDomain (Localization.AtPrime p)

def ringHomEventuallyDef (𝒰 : Ultrafilter ℕ) {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] (ℓ : (∀ k, L k) →+* Ω) : Prop :=
  Function.Surjective ℓ ∧ ∀ w, ℓ w = 0 ↔ ∀ᶠ k in 𝒰, w k = 0

def ringHomDef_15 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (L : ℕ → Type) [∀ k, Field (L k)],
  (∃ (Ω : Type) (_ : Field Ω) (ℓ : (∀ k, L k) →+* Ω), ringHomEventuallyDef 𝒰 ℓ) ∧ ∀ (E : ℕ → Type) [∀ k, Field (E k)] (K Ω : Type)
    [Field K] [Field Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω) (φ : ∀ k, E k →+* L k), ringHomEventuallyDef 𝒰 e →
      ringHomEventuallyDef 𝒰 ℓ →
      ((∀ k, CharZero (E k)) → CharZero K) ∧ ∃ ψ : K →+* Ω, ∀ w, ψ (e w) = ℓ fun k => φ k (w k)

def ringHomAlgHomDef_29 (P : ∀ {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) → ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), ringHomEventuallyDef 𝒰 e →
    ringHomEventuallyDef 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P e ℓ

def AuxNs5101 : Prop := ringHomAlgHomDef_29 fun {E L} _ _ _ {K _} _ _ _ e ℓ => ∀ (n : ℕ)
  (G : ∀ k, MvPolynomial (Fin 2) (E k)), (∀ k, G k ≠ 0 ∧ (G k).totalDegree ≤ n) → ∃ H : MvPolynomial (Fin 2) K, H ≠ 0 ∧
    H.totalDegree ≤ n ∧ (∀ m, H.coeff m = e fun k => (G k).coeff m) ∧
      ∀ z : Fin 2 → ∀ k, L k, aeval (fun i => ℓ (z i)) H = ℓ fun k => aeval (fun i => z i k) (G k)

def intermediateFieldFinrankDef : Prop := ringHomAlgHomDef_29 fun {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (M : ∀ k, IntermediateField (E k) (L k))
    (n r : ℕ)
  (b : Fin r → ∀ k, L k), (∀ k, FiniteDimensional (M k) (L k) ∧ finrank (M k) (L k) ≤ n ∧
    adjoin (M k) (Set.range fun i => b i k) = ⊤) → ∃ M' : IntermediateField K Ω,
      (∀ f, f ∈ M' ↔ ∃ w, ℓ w = f ∧ ∀ k, w k ∈ M k) ∧ adjoin M' (Set.range fun i => ℓ (b i)) = ⊤

def auxDef_1402 : Prop := ringHomAlgHomDef_29 fun {E L} _ _ _ {K _} _ _ _ _ ℓ => ∀ x : ∀ k, L k,
  (∀ k, Transcendental (E k) (x k)) → Transcendental K (ℓ x) ∧
    ∀ w, (∀ k, w k ∈ (E k)⟮x k⟯) → IsAlgebraic K⟮ℓ x⟯ (ℓ w) → ℓ w ∈ K⟮ℓ x⟯

def intermediateFieldDef_11 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
  (M M' : IntermediateField K Ω) (r : ℕ) (b : Fin r → Ω), M ≤ M' → (∀ f ∈ M', IsAlgebraic M f → f ∈ M) →
  (∀ i, IsAlgebraic M (b i)) → adjoin M' (Set.range b) = ⊤ → ∀ f, IsAlgebraic M f → f ∈ M ⊔ adjoin K (Set.range b)

def finrankDef_21 : Prop := ringHomAlgHomDef_29 fun {E L} _ _ _ {K _} _ _ _ _ ℓ => ∀ (x : ∀ k, L k) (n r : ℕ) (b : Fin r → ∀ k,
    L k),
  (∀ k, Transcendental (E k) (x k) ∧ FiniteDimensional (E k)⟮x k⟯ (L k) ∧ finrank (E k)⟮x k⟯ (L k) ≤ n ∧
    adjoin (E k) (Set.range fun i => b i k) = ⊤) → (∀ i, IsAlgebraic K⟮ℓ x⟯ (ℓ (b i))) →
      ∀ f, IsAlgebraic K⟮ℓ x⟯ f → f ∈ K⟮ℓ x⟯ ⊔ adjoin K (Set.range fun i => ℓ (b i))

def AuxNs5873 : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
  (G : MvPolynomial (Fin 2) E), (AuxNs3650 n z G → Algebra.Transcendental E L → ∃ j, Transcendental E (z j)) ∧
    ∀ j, Transcendental E (z j) → (G ≠ 0 → aeval z G = 0 → ∀ i, IsAlgebraic E⟮z j⟯ (z i)) ∧
      (AuxNs3650 n z G → FiniteDimensional E⟮z j⟯ L ∧ finrank E⟮z j⟯ L ≤ n)

def AuxNs185 : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L),
  (∀ j, Transcendental E (z j) ∧ FiniteDimensional E⟮z j⟯ L ∧ finrank E⟮z j⟯ L ≤ n) →
    ∃ G : MvPolynomial (Fin 2) E, G ≠ 0 ∧ G.totalDegree ≤ 2 * n ∧ aeval z G = 0

def mvpolyRingHomDef_4 : Prop := ringHomAlgHomDef_29 fun {E L} _ _ _ {K _} _ _ _ _ ℓ => ∀ (A B : Type) [CommRing A] [CommRing B]
  [Algebra A B] (u w : B) (N n : ℕ) (t : ∀ k, A →+* E k) (ρ : ∀ k, B →+* L k) (z : Fin 2 → ∀ k, L k)
  (G : ∀ k, MvPolynomial (Fin 2) (E k)), Algebra.FiniteType A B → auxDef_8461 A u w N →
  (∀ k, Algebra.Transcendental (E k) (L k) ∧ AuxNs48 (t k) (ρ k) ∧ ρ k w ≠ 0 ∧ AuxNs3650 n (fun i => z i k) (G k)) →
    (∃ j, Transcendental K (ℓ (z j))) ∧
      adjoin K (Set.range fun b => ℓ fun k => ρ k b) = adjoin K (Set.range fun i => ℓ (z i))

def AuxNs4443 : Prop := ∀ (E : Type) [Field E] [CharZero E] (k : Subfield E) (α : E), Transcendental k α →
  ∃ σ : ℕ → E →+* AlgebraicClosure E, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = algebraMap E _ a

def AuxNs2275 : Prop := ∀ (E L K Ω : Type) [Field E] [Field L] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra E L]
  [Algebra K Ω] (σ : E →+* K) (x : L) (x' : Ω), Transcendental E x → FiniteDimensional E⟮x⟯ L → Transcendental K x' →
    ∃ ψ : L →+* Ω, ψ.comp (algebraMap E L) = (algebraMap K Ω).comp σ ∧ ψ x = x'

def auxDef_132 : Prop := ∀ (ι K : Type) [Field K] (w : ι → K) (α : K), IsAlgebraic (Subfield.closure (Set.range w)) α →
  ∃ P : Polynomial (MvPolynomial ι ℤ), P.map (eval₂Hom (Int.castRingHom K) w) ≠ 0 ∧
    (P.map (eval₂Hom (Int.castRingHom K) w)).IsRoot α

def AuxNs324 : Prop := ∀ (A B E L : Type) [CommRing A] [CommRing B] [Algebra A B] [Field E] [CharZero E] [Field L]
  [Algebra E L] (g a : A) (t : A →+* E) (ρ : B →+* L) (n : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E)
  (k : Subfield E), auxDef_12003 B g → Algebra.Transcendental E L → t g ≠ 0 → AuxNs48 t ρ → AuxNs3650 n z G →
  (∀ m, G.coeff m ∈ k) → IsAlgebraic k (t a)

def AuxNs4643 : Prop := ∀ (E : Type) [Field E] [NumberField E] (p : Polynomial E) (α : E), p ≠ 0 → p.IsRoot α →
  logHeight₁ α ≤ 2 * ∑ i ∈ p.support, logHeight₁ (p.coeff i) + finrank ℚ E * p.natDegree

def AuxNs1919 : Prop := ∀ (ι : Type) [Fintype ι] (P : Polynomial (MvPolynomial ι ℤ)), ∃ c : ℝ, ∀ (E : Type) [Field E]
  [NumberField E] (w : ι → E) (α : E), P.map (eval₂Hom (Int.castRingHom E) w) ≠ 0 →
    (P.map (eval₂Hom (Int.castRingHom E) w)).IsRoot α → logHeight₁ α ≤ c * (∑ i, logHeight₁ (w i) + finrank ℚ E)

def numberFieldMvpolyFinrankDef_62 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (g a : A) (u w : B) (N n : ℕ),
  Algebra.FiniteType A B → auxDef_8461 A u w N → auxDef_12003 B g → ∃ c : ℕ, ∀ (E L : Type) [Field E] [NumberField E] [Field L]
    [Algebra E L] (t : A →+* E) (ρ : B →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E), Algebra.Transcendental E L →
    AuxNs48 t ρ → ρ w ≠ 0 → t g ≠ 0 → AuxNs3650 n z G → logHeight₁ (t a) ≤ c * (numberFieldMvpolyCoeffDef G + finrank ℚ E)

structure aux_decl_937 {L : Type} [Field L] (β : ℕ+ → Set L) : Prop where
  mono : ∀ M N, β M ⊆ β (M * N)
  mul : ∀ M N, ∀ x ∈ β M, ∀ y ∈ β N, x * y ∈ β (M * N)
  add : ∀ M N, ∀ x ∈ β M, ∀ y ∈ β N, x + y ∈ β (2 * M * N)
  total : ∀ x, x ∈ β 1 ∨ x⁻¹ ∈ β 1
  inv : ∀ N : ℕ+, ((N : ℕ) : L)⁻¹ ∈ β N

def numberFieldPlaceRingHomDef : Prop := ∀ (L : Type) [Field L], (∀ W : ValuationSubring L,
    aux_decl_937 fun N => {x | ((N : ℕ) : L) * x ∈ W}) ∧
  (∀ χ : L →+* ℂ, aux_decl_937 fun N => {x | ‖χ x‖ ≤ (N : ℕ)}) ∧
    ∀ [NumberField L] (v : FinitePlace L), aux_decl_937 fun N => {x | v (((N : ℕ) : L) * x) ≤ 1}

def ringHomEventuallyDef_2 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (β : ∀ k, ℕ+ → Set (L k)), ringHomEventuallyDef 𝒰 ℓ → (∀ k, aux_decl_937 (β k)) → ∃ O : ValuationSubring Ω,
    (∀ w, ℓ w ∈ O ↔ ∃ N, ∀ᶠ k in 𝒰, w k ∈ β k N) ∧ ∀ n : ℕ, (n : Ω)⁻¹ ∈ O

def sumDef_183 : Prop := ∀ (n m : ℕ) (N : ℕ+), ∃ M : ℕ+, ∀ (L : Type) [Field L] (β : ℕ+ → Set L) (e : Fin n → L),
    aux_decl_937 β →
  (∀ γ : Fin n → L, (∀ l, γ l ∈ β N ∧ e l ∈ β N) → ∑ l, γ l * e l ∈ β (N * M)) ∧ (e ≠ 0 → ∃ l, e l ≠ 0 ∧
    ∀ (γ : Fin n → L) (w : L), (∀ l', γ l' ∈ β N) → w ∈ β N → w * ((∑ l', γ l' * e l') / e l) ^ m ∈ β (N * M))

section
variable {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]

def auxDef_2399 (τ : L) (M : ℕ) (H : ℝ) (z : L × L × E) : Prop := D E L z.1 = z.2.1 • D E L τ ∧ z.2.1 ≠ 0 ∧
  finrank E⟮z.1⟯ L ≤ M ∧ z.2.2 ≠ 0 ∧ logHeight₁ z.2.2 ≤ H

omit [NumberField E] in
def AuxNs1035 (b : Set L) (m : ℕ) (s : L) (z : L × L × E) : Prop :=
  z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (algebraMap E L z.2.2 / z.2.1) ^ m ∈ b

end

def measurableIntegralFinrankDef : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u d : K) (φ : ℂ → ℝ≥0∞) (f : ℂ → ℝ≥0∞),
  Transcendental F t → d ≠ 0 → D F K u = d • D F K t → Measurable φ →
  (∀ T, f T = ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖χ.1.1 d‖ₑ ^ 2 * φ (χ.1.1 u)) →
    Measurable f ∧ ∫⁻ T, f T ≤ finrank F⟮u⟯ K * ∫⁻ z, φ z

def integralComplexDistDef_2 : Prop := ∀ N δ : ℝ, 0 < δ → ∃ c : ℝ, ∀ r : ℝ, 0 < r →
  ∫⁻ z in Metric.closedBall (0 : ℂ) N, ENNReal.ofReal ((max ‖z‖ r)⁻¹ ^ 2) ≤ ENNReal.ofReal (c * (max 1 r⁻¹) ^ δ)

def ringHomComplexNormDef_4 : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), numberFieldDef_95 fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M → (∀ z ∈ Z,
    auxDef_2399 τ M H z) →
    (∀ χ : AuxNs43 K σ, ∃ z ∈ Z, AuxNs1035 {x | ‖χ.1 x‖ ≤ N} m s z) →
      integralRingHomComplexDef σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def algHomDef_227 : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (v : AbsoluteValue F ℝ) (m M N : ℕ) (τ s : K) (H : ℝ),
  Transcendental F τ → (∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
    ∃ z : K × K × F, auxDef_2399 τ M H z ∧ AuxNs1035 {x | (N : K) * x ∈ W} m s z) →
      IsLogarithmic2 (((N : K) * s) • aux_decl_196 F m (D F K τ)) v

def AuxNs303 : Prop := ∀ (E : Type) [Field E] [NumberField E] (n n' m k N : ℕ) (a : Fin n → E) (b : Fin n' → E) (l : E)
  (α : InfinitePlace E → E) (α' : FinitePlace E → E), 0 < m → 0 < N → a ≠ 0 → b ≠ 0 → l ≠ 0 → (Set.range α').Finite →
  (∀ v : InfinitePlace E, α v ≠ 0 ∧ ∃ j, ∀ i, ∃ G, v G ≤ N ∧ l * a i ^ m = G * b j ^ m * α v ^ k) →
  (∀ v : FinitePlace E, α' v ≠ 0 ∧ ∃ j, ∀ i, ∃ G, v (N * G) ≤ 1 ∧ l * a i ^ m = G * b j ^ m * α' v ^ k) →
    m * (logHeight a - logHeight b) ≤ k * (∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) +
      ∑ᶠ v : FinitePlace E, Real.log (v (α' v))) + 2 * finrank ℚ E * Real.log N

end AuxNs409
end aux_sym_5167.AuxNs2369
