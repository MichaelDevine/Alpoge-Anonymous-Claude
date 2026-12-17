module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial IntermediateField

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
  hζ : (ζ : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : auxDef_5737 s) / g₀) P = ((ringHomDef (MvPolynomial.X j) : auxDef_9537 s) : auxDef_5737 s)

def polyFinrankDef_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → auxDef_9537 s), 2 ≤ X → n ≤ b → (∀ k, AuxNs211 X b (g k)) →
    Module.finrank (localizationDef_13 s) (adjoin (localizationDef_13 s) (Set.range fun k => (g k : auxDef_5737 s))) ≤ b →
    ∃ Θ : auxDef_9537 s, AuxNs211 X (G b) Θ ∧ (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯

def numberFieldFinrankDef_95 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : AuxNs343 X b s r (aux_sym_10132 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (AuxNs4659 X (G b) s d S.aux_sym_313 fun i => σ i x₀)

structure PolyRingHomComplexStruct (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : auxDef_9537 s) (f : Φ → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) where
  dl : mvpolyDef_89 s
  δ : mvpolyDef_89 s
  el : Φ → Polynomial (mvpolyDef_89 s)
  small : aux_sym_270 X b dl ∧ aux_sym_270 X b δ ∧ AuxNs6277 X b (minpoly (mvpolyDef_89 s) Θ) ∧
    ∀ φ, AuxNs6277 X b (el φ) ∧ AuxNs6277 X b (minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((ringHomDef dl : auxDef_9537 s) : auxDef_5737 s) * (f φ : auxDef_5737 s) = (Polynomial.aeval Θ (el φ) : auxDef_9537 s)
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

def polyCardDef_4 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : auxDef_9537 s) (f : Φ → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → AuxNs211 X b Θ → (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b → (∀ φ, aux_sym_907 X b (f φ)) →
    Nonempty (PolyRingHomComplexStruct X (G b) Θ f)

def optionDef_16 {s : ℕ} {K : intermediateFieldDef_17 s} {aux_sym_4990 : Type} (v : aux_sym_4990 → K) (β : Fin s → Option aux_sym_4990) (i : Fin s) : K :=
  (β i).elim (mvpolyAlgHomDef_19 K i) v

def AuxNs4274 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (aux_sym_4990 : Type) [Fintype aux_sym_4990] [DecidableEq aux_sym_4990] (Θ : auxDef_9537 s) (𝒟 : AuxNs2465 (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯)
    (v : aux_sym_4990 → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯), 2 ≤ X → 0 < s → s ≤ b → AuxNs211 X b Θ →
    (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b → (∀ a, aux_sym_907 X b (v a)) →
    ∃ (S : Finset (Fin s → Option aux_sym_4990)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (optionDef_16 v β) ≠ 0 ∧ aux_sym_270 X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (optionDef_16 v (par β)) * aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (mvpolyAlgHomDef_19 _ (pos β)) (optionDef_16 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (optionDef_16 v β))) ∧
      ∀ H : Fin s → aux_sym_4990, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def subringDef_22 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : AuxNs323 d, (b.aux_sym_363 ζ x, b.aux_sym_363 ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.aux_sym_5438 ζ x g j, b.aux_sym_5438 ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → AuxNs323 d, (∀ a, (((H a).aux_sym_363 ζ x)⁻¹, ((H a).aux_sym_363 ζ' x')⁻¹) ∈ Γ) →
      (aux_sym_343 ζ x g H, aux_sym_343 ζ' x' g' H) ∈ Γ

def derivationMatrixDetDef_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : AuxNs323 d) j, D j (b.aux_sym_363 ζ x) = b.aux_sym_5438 ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → AuxNs323 d, (∀ a, (H a).aux_sym_363 ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * aux_sym_343 ζ x (fun i j => D j (x i)) H

def mvpolyOptionAevalDef_2 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : AuxNs323 d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, aux_sym_270 2 (G d) P ∧ aux_sym_270 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.aux_sym_363 ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def galoisIntermediateFieldNumberFieldDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def matrixDetSumDef_6 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def numberFieldPolyFinrankDef_59 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def auxDef_4004 : Prop := numberFieldPolyFinrankDef_59 → AuxNs6582 numberFieldFinrankLogDef_93

def auxDef_3196 : Prop :=
  numberFieldPolyFinrankDef_59 → AuxNs6889 → auxDef_4380 → polyCoeffDef_7 → polyRingHomComplexDef_2 → AuxNs6582 polyFinrankDef_2 →
    AuxNs6582 numberFieldFinrankDef_95

def auxDef_7685 : Prop :=
  auxDef_4380 → AuxNs6889 → mvpolyCoeffDef_16 → polyTraceFinrankDef → AuxNs6582 polyAevalDef_3

def auxDef_11403 : Prop :=
  mvpolyAevalDef_75 → auxDef_4380 → polyTraceFinrankDef → AuxNs159 → AuxNs6582 AuxNs6562

def auxDef_9566 : Prop :=
  auxDef_4380 → AuxNs6889 → mvpolyCoeffDef_16 → polyTraceFinrankDef → AuxNs159 → AuxNs6582 mvpolyOptionDef_21

def auxDef_675 : Prop := AuxNs159 → AuxNs6582 mvpolyOptionDef_21 → AuxNs6582 AuxNs4274

def auxDef_7756 : Prop :=
  mvpolyAevalDef_75 → auxDef_4380 → AuxNs6889 → polyCoeffDef_7 → polyRingHomComplexDef_2 → AuxNs4139 → mvpolyCoeffDef_16 → polyTraceFinrankDef →
    AuxNs6582 polyAevalDef_3 → AuxNs6582 polyCardDef_4

def auxDef_8681 : Prop :=
  mvpolyAevalDef_75 → auxDef_4380 → AuxNs6889 → polyCoeffDef_7 → polyRingHomComplexDef_2 → AuxNs4139 → mvpolyCoeffDef_16 → polyTraceFinrankDef →
    AuxNs6582 AuxNs3049

end aux_sym_5167.aux_sym_10678.AuxNs6472
