import Proofs.General.AuxDefs40
import Proofs.Scheme.SchemeIntermediateFieldNumberField21

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open aux_sym_5167.aux_sym_7962.Field (laurentAlgHomDef_5 auxDef_10119)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def idealSubalgebraDef_8 (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def AuxNs5212 (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def localRingAlgHomDef_2 [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def auxDef_9106 (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ auxDef_11259 κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def laurentAlgHomDef_3 (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  auxDef_9106 g w φ ∧ laurentAlgHomDef_5 j φ.1 ∧ (j φ.1).order < 0

def laurentAlgHomDef_18 (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), laurentAlgHomDef_3 g w j φ ∧ idealSubalgebraDef_8 (aux_sym_354 O φ.1) T

end

def aux_decl_41 {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = aux_sym_5398 y}

def auxDef_6626 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    auxDef_11259 F K g → (∃ t, (j t).order = 1) → P g w O j

structure SubalgebraStruct {M : AuxNs400} (Γ : aux_sym_2892 M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  aux_sym_939 : AuxNs5212 M.aux_sym_10633 (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  aux_sym_7162 : SubalgebraStruct2 (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.auxDef_206 Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ SubalgebraStruct2 B'

def finrankDef_72 : Prop := auxDef_10119 fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), laurentAlgHomDef_5 j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ aux_sym_354 k y ↔ laurentAlgHomDef_5 j f

def laurentAlgHomDef_10 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → auxDef_11259 k K 0 ∧ aux_sym_354 k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, auxDef_11259 k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → laurentAlgHomDef_5 j u ∧ (j u).order = -1

def AuxNs5559 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), auxDef_9106 g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), AuxNs3968.auxDef_8378 μ Φ ∧
    (∀ f, laurentAlgHomDef_5 j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, laurentAlgHomDef_5 j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → laurentAlgHomDef_3 g w.1 j f)

def auxDef_11749 : Prop := auxDef_6626 fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), auxDef_9106 g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (aux_sym_354 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def algHomCoeffDef_2 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), laurentAlgHomDef_3 g w.1 j φ →
  (∀ f, f ∈ aux_sym_354 O φ.1 ↔ laurentAlgHomDef_5 j f ∧ f ∈ V) ∧ Algebra.adjoin F (aux_sym_354 O φ.1 : Set K) = aux_sym_354 F φ.1 ∧
    (∀ f ∈ aux_sym_354 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ aux_sym_354 O φ.1) ∧
      ∃ s : aux_sym_354 O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def ringHomAlgHomDef_63 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), auxDef_9106 g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ aux_sym_354 O φ.1} = aux_sym_354 κ (ρ φ)

def auxDef_6337 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (W : ValuationSubring M.K), localRingAlgHomDef_2 M.O W →
  ∃ Q A, aux_decl_578 Γ Q A ∧ AuxNs4911 W (A : Set M.K)

def auxDef_6555 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) Q A (T : Set (ValuationSubring M.K)), aux_decl_578 Γ Q A →
  AuxNs5212 M.aux_sym_10633 T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def auxDef_5617 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) P₀ T B, SubalgebraStruct Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, localRingAlgHomDef_2 M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, aux_decl_578 Γ Q A →
    AuxNs4911 W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def auxDef_10529 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) P₀ T B, SubalgebraStruct Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, localRingAlgHomDef_2 M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, localRingAlgHomDef_2 M.O W → W.valuation (y - b) < 1

def subalgebraDef_6 : Prop := localRingDef_7 fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def auxDef_11800 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) P₀ T B, SubalgebraStruct Γ P₀ T B → idealSubalgebraDef_8 B T

def subalgebraDef_10 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), aux_decl_856 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → AuxNs5212 𝒜 (insert P₀ T) → laurentAlgHomDef_18 g w.1 O j T

def idealDef_20 : Prop := auxDef_6626 fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff_2 j)), (∀ f (a : regularOff_2 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    laurentAlgHomDef_18 g w.1 O j T → DivisorReduction2 g I w.1

def laurentSubmoduleAlgHomDef_2 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : regularOff_2 j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (regularOff_2 j)), AuxNs2932 g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (regularOff_2 j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    laurentAlgHomDef_3 g w.1 j φ ∧ ∀ f (a : regularOff_2 j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def idealDef_14 : Prop := auxDef_6626 fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff_2 j)), (∀ f (a : regularOff_2 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    DivisorReduction2 g I w.1 → laurentAlgHomDef_18 g w.1 O j T

def polyLocalRingDef : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def auxDef_4170 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ laurentAlgHomDef_3 g w.1 j φ ∧ aux_sym_354 O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), laurentAlgHomDef_3 g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ aux_sym_354 O φ.1 = Algebra.adjoin O {y}

def polyAevalDef_4 : Prop := auxDef_6626 fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (laurentAlgHomDef_18 g w.1 O j T ↔ AuxNs6688 f w)

def AuxNs5088 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = aux_sym_5398 y → (∀ f, AuxNs4283 y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def ringHomAlgHomDef_53 : Prop := auxDef_13539 fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) ∧ ∀ y, e '' aux_sym_5398 (i y) = aux_sym_5398 y

def schemeRingHomAlgHomDef_5 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (aux_sym_391 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    aux_decl_856 𝒜 ∧ AuxNs5212 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' aux_sym_5398 y}

def auxDef_11116 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F) (O : ValuationSubring F)
  (φ : C.field) (G : AuxNs6868 O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (aux_sym_354 O φ).val.toRingHom ≫ G.a

def auxDef_10961 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (O : ValuationSubring F) (φ : C.field)
  (G : AuxNs6868 O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (aux_sym_354 O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = aux_sym_5398 y →
    (∀ p : PrimeSpectrum (aux_sym_354 O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (aux_sym_354 O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def schemeIdealRingHomDef_2 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : AuxNs6868 R φ)
  (J : Ideal (aux_sym_354 R φ)) (s : aux_sym_354 R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (aux_sym_354 R φ ⧸ J) →
  Algebra.Etale R (aux_sym_354 R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (aux_sym_354 R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (aux_sym_354 R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def numberFieldPlaceLaurentDef (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → laurentAlgHomDef_15 P.x j → Q P w O j

def auxDef_8391 : Prop := numberFieldPlaceLaurentDef fun P w O j => P.auxDef_2097 O → laurentAlgHomDef_18 P.C.aux_sym_2928 w.1 O j (aux_decl_41 (P.Δ : Set P.C.X))

def auxDef_8416 : Prop := numberFieldPlaceLaurentDef fun P w O j => laurentAlgHomDef_18 P.C.aux_sym_2928 w.1 O j (aux_decl_41 (P.Δ : Set P.C.X)) → P.auxDef_2097 O

end aux_sym_5167.AuxNs2369
