import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly130

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial IntermediateField
structure AuxNs4659 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : auxDef_9537 s
  hΘ : AuxNs211 X b Θ ∧ (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b
  χ : auxDef_9537 s →+* ℂ
  hχ : ∀ i, χ (ringHomDef (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → auxDef_9537 s
  hy : ∀ i, (y i : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ∧ AuxNs211 X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : auxDef_9537 s
  hζ : (ζ : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : auxDef_5737 s) / g₀) P = ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s)

def numberFieldFinrankDef_95 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : AuxNs343 X b s r (aux_sym_10132 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (AuxNs4659 X (G b) s d S.aux_sym_313 fun i => σ i x₀)

structure PolyRingHomComplexStruct (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : auxDef_9537 s)
    (f : Φ → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) where
  dl : mvpolyDef_89 s
  δ : mvpolyDef_89 s
  el : Φ → Polynomial (mvpolyDef_89 s)
  small : aux_sym_270 X b dl ∧ aux_sym_270 X b δ ∧ AuxNs6277 X b (minpoly (mvpolyDef_89 s) Θ) ∧
    ∀ φ, AuxNs6277 X b (el φ) ∧ AuxNs6277 X b (minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((ringHomDef dl : auxDef_9537 s) : auxDef_5737 s) * (f φ : auxDef_5737 s) =
    (Polynomial.aeval Θ (el φ) : auxDef_9537 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = mvpolyAlgHomDef_19 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (aux_sym_2771 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mvpolyDef_89 s) Θ).eval₂ (aeval T').toRingHom aux_sym_2771 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom aux_sym_2771) →
    IsUnit ((minpoly (mvpolyDef_89 s) Θ).derivative.eval₂ (aeval T').toRingHom aux_sym_2771) ∧
    (∀ φ, (minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom aux_sym_2771) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : auxDef_9537 s →+* ℂ, χ (ringHomDef δ) ≠ 0 → ∀ φ,
    ((minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (el φ))).map (χ.comp ringHomDef)).Separable ∧
    ∀ c, ((minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (el φ))).map (χ.comp ringHomDef)).IsRoot c →
      ∃ ϑ, ((minpoly (mvpolyDef_89 s) Θ).map (χ.comp ringHomDef)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp ringHomDef) ϑ

def optionDef_16 {s : ℕ} {K : intermediateFieldDef_17 s} {aux_sym_4990 : Type} (v : aux_sym_4990 → K) (β : Fin s → Option aux_sym_4990)
    (i : Fin s) : K :=
  (β i).elim (mvpolyAlgHomDef_19 K i) v

def numberFieldPolyFinrankDef_59 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def auxDef_4004 : Prop := numberFieldPolyFinrankDef_59 → AuxNs6582 numberFieldFinrankLogDef_93

def auxDef_8681 : Prop :=
  mvpolyAevalDef_75 → auxDef_4380 → AuxNs6889 → polyCoeffDef_7 → polyRingHomComplexDef_2 → AuxNs4139 → mvpolyCoeffDef_16 →
      polyTraceFinrankDef →
    AuxNs6582 AuxNs3049

end aux_sym_4781.aux_sym_8528
