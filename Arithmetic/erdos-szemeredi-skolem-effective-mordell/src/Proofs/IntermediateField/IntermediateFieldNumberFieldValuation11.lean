module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation23

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module NumberField IsDedekindDomain AuxNs4886
open scoped NNReal ENNReal nonZeroDivisors

def ringHomComplexEnnrealDef {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : AuxNs1953 L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.integralRingHomAlgHomDef σ

section
variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ}

def AuxNs19 (φ : F) (x : Fin g → F) : Prop :=
  AuxNs146 aux_sym_7787 x ∧ φ ≠ 0 ∧ ∀ σ : aux_sym_7787 →+* ℂ, 0 < ringHomComplexEnnrealDef σ φ x ∧ ringHomComplexEnnrealDef σ φ x < ⊤

def AuxNs769 (φ : F) (x : Fin g → F) : Prop := ∃ (c : aux_sym_7787) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, RegularOnInternal aux_sym_7787 (S : Set F) (aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * φ) x)
end

def AuxNs3603 {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F] (a : L →+* aux_sym_7787)
    (ψ : K →+* F) : Prop := IsCompositumInternal a (algebraMap L K) (algebraMap aux_sym_7787 F) ψ

def aux_sym_3292.AuxNs4698 (s : aux_sym_3292) {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure AuxNs3784 (E H : Type) [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] where
  t : H → E ≃ₐ[aux_sym_7787] E
  H₀ : AddSubgroup H
  r : H → E
  aux_sym_5575 : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  aux_sym_3787 : ∀ m, r m ≠ 0
  fld_2334 : ∀ m m', ∃ c : aux_sym_7787, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap aux_sym_7787 E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace AuxNs3784
variable {E H : Type} [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] (Θ : AuxNs3784 E H)

def auxDef_5329 (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def algHomDef_87 (G : AddSubgroup H) {F : Type} [Field F] [Algebra aux_sym_7787 F] (j : F →ₐ[aux_sym_7787] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def AuxNs3158 {Φ : Type} [Field Φ] [Algebra aux_sym_7787 Φ] (i₁ i₂ μ : E →ₐ[aux_sym_7787] Φ) : Prop :=
  ringHomAlgHomDef_68 i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[aux_sym_7787] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def algHomDef_7 : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra aux_sym_7787 Φ) (i₁ i₂ μ : E →ₐ[aux_sym_7787] Φ), Θ.AuxNs3158 i₁ i₂ μ
end AuxNs3784

def auxDef_13793 (P : ∀ (E H : Type) [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H], AuxNs3784 E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] [Finite H] (Θ : AuxNs3784 E H), P E H Θ

def numberFieldRingHomDef_7 (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F],
    (L →+* aux_sym_7787) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra aux_sym_7787 F] (a : L →+* aux_sym_7787) (ψ : K →+* F), AuxNs3603 a ψ → P L K F a ψ

def intermediateFieldAlgHomIUnionDef (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)] (F : Type)
    [Field F] [Algebra aux_sym_7787 F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)] (F : Type) [Field F]
    [Algebra aux_sym_7787 F] (i : ∀ j, E j →ₐ[aux_sym_7787] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    AuxNs348 i → IntermediateField.adjoin aux_sym_7787 (⋃ j, Set.range (i j)) = ⊤ → (∀ j, AuxNs146 aux_sym_7787 (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def numberFieldRingHomAlgHomDef_13 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : AuxNs1953 L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  AuxNs50 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K'), Q L' j w' c

def primeCardDef : Prop := auxDef_13793 fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.auxDef_5329 G G') ∧ Θ.auxDef_5329 Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.auxDef_5329 G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' aux_sym_3778 : AddSubgroup H) (l : ℕ), Θ.auxDef_5329 G₀ G₀' → Θ.auxDef_5329 G₁ aux_sym_3778 → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → aux_sym_3778 ≤ G₀' ∧ aux_sym_3778.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : aux_sym_7787, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def AuxNs1529 : Prop := auxDef_13793 fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField aux_sym_7787 E, Θ.algHomDef_87 G F.val) ∧ auxDef_7897 fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[aux_sym_7787] E) (j' : F' →ₐ[aux_sym_7787] E), G ≤ G' → Θ.algHomDef_87 G j → Θ.algHomDef_87 G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def AuxNs1694 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra aux_sym_7787 F₁] [Algebra aux_sym_7787 F₂]
  [Algebra aux_sym_7787 F] (i₁ : F₁ →ₐ[aux_sym_7787] F) (i₂ : F₂ →ₐ[aux_sym_7787] F), ringHomAlgHomDef_68 i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[aux_sym_7787] F₁) (σ₂ : F₂ ≃ₐ[aux_sym_7787] F₂),
      ∃! τ : F ≃ₐ[aux_sym_7787] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def AuxNs6034 : Prop := auxDef_13793 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ]
  (i₁ i₂ : E →ₐ[aux_sym_7787] Φ) (G G' : AddSubgroup H) (y : Φ), ringHomAlgHomDef_68 i₁ i₂ → (∀ (τ : Φ ≃ₐ[aux_sym_7787] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin aux_sym_7787 (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def AuxNs1333 : Prop := auxDef_13793 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ]
  (i₁ i₂ μ : E →ₐ[aux_sym_7787] Φ) (G G' : AddSubgroup H), Θ.AuxNs3158 i₁ i₂ μ → Θ.auxDef_5329 G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[aux_sym_7787] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def AuxNs126 : Prop := auxDef_13793 fun E H _ _ _ Θ => Θ.algHomDef_7 → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra aux_sym_7787 F₁] [Algebra aux_sym_7787 F₂] (j₁ : F₁ →ₐ[aux_sym_7787] E) (j₂ : F₂ →ₐ[aux_sym_7787] E) (G₀ G₁ G₀' aux_sym_3778 : AddSubgroup H)
  (a b : H) (ζ : aux_sym_7787) (σ₁ : F₁ ≃ₐ[aux_sym_7787] F₁) (σ₂ : F₂ ≃ₐ[aux_sym_7787] F₂), Θ.auxDef_5329 G₀ G₀' → Θ.auxDef_5329 G₁ aux_sym_3778 → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.algHomDef_87 G₀ j₁ → Θ.algHomDef_87 aux_sym_3778 j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F) (i₁ : F₁ →ₐ[aux_sym_7787] F) (i₂ : F₂ →ₐ[aux_sym_7787] F) (σ τ : F ≃ₐ[aux_sym_7787] F)
      (y : F), ringHomAlgHomDef_68 i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap aux_sym_7787 F ζ * (σ y * τ y)

def AuxNs266 : Prop := auxDef_13793 fun E H _ _ _ Θ => Θ.algHomDef_7 → auxDef_7897 fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[aux_sym_7787] E) (j' : F' →ₐ[aux_sym_7787] E) (s : aux_sym_3292) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.auxDef_5329 G G' → Θ.algHomDef_87 G j → Θ.algHomDef_87 G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * valuationEnnrealNnrealDef s φ x ≤ valuationEnnrealNnrealDef s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def AuxNs2346 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : AuxNs1953 L F g, AuxNs146 L (fun j => (m.coord j : F)) ∧
    ∀ σ, ringHomComplexEnnrealDef σ (m.coeff : F) (fun j => (m.coord j : F)) = m.integralRingHomAlgHomDef σ) ∧
  ∀ (φ : F) (x : Fin g → F), AuxNs146 L x → φ ≠ 0 →
    (∃ m : AuxNs1953 L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → ringHomComplexEnnrealDef σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ x

def AuxNs3753 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → AuxNs146 aux_sym_7787 x → φ ≠ 0 → AuxNs146 aux_sym_7787 (algebraMap E F ∘ x) ∧ ∀ σ : aux_sym_7787 →+* ℂ,
    ringHomComplexEnnrealDef σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * ringHomComplexEnnrealDef σ φ x

def AuxNs6533 : Prop := intermediateFieldAlgHomIUnionDef fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => AuxNs146 aux_sym_7787 y

def AuxNs2385 : Prop := intermediateFieldAlgHomIUnionDef fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : aux_sym_7787 →+* ℂ,
  (∀ j, ringHomComplexEnnrealDef σ (φ j) (x j) < ⊤) → ringHomComplexEnnrealDef σ ψ y = ∏ j, ringHomComplexEnnrealDef σ (φ j) (x j)

def AuxNs1853 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (AuxNs146 L x ↔ AuxNs146 aux_sym_7787 (ψ ∘ x)) ∧ (AuxNs146 L x → φ ≠ 0 → ∀ σ : aux_sym_7787 →+* ℂ,
    ringHomComplexEnnrealDef σ (ψ φ) (ψ ∘ x) = ringHomComplexEnnrealDef (σ.comp a) φ x)

def AuxNs6112 : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] (i : E →ₐ[aux_sym_7787] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : aux_sym_7787), AuxNs769 φ x →
    aux_sym_198 aux_sym_7787 φ' x' = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * i φ) (i ∘ x) → AuxNs769 φ' x') ∧
  intermediateFieldAlgHomIUnionDef fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, AuxNs769 (φ j) (x j)) → AuxNs769 ψ y

def AuxNs3966 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* aux_sym_7787),
  (∀ w, ∃ s : aux_sym_3292, s.AuxNs4698 a w) ∧ (∀ s : aux_sym_3292, ∃ w, s.AuxNs4698 a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : aux_sym_7787 →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* aux_sym_7787, a'.comp b = a

def AuxNs3762 : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset aux_sym_7787), ∃ L₁ : IntermediateField ℚ aux_sym_7787, FiniteDimensional ℚ L₁ ∧ (C : Set aux_sym_7787) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* aux_sym_7787), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, AuxNs3603 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap aux_sym_7787 F '' Set.range a')

def AuxNs6258 : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : aux_sym_3292) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.AuxNs4698 a w → AuxStruct170 w O T → AuxNs146 L T →
    ∃ v : Valuation F ℝ≥0, AuxNs3083 s v ∧ AuxNs564 v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def AuxNs632 : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : aux_sym_3292) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), ValuationNnrealStruct s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* aux_sym_7787) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ AuxNs3603 a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.AuxNs4698 a' w' ∧ AuxStruct170 w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def AuxNs1368 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), AuxNs146 L x → I ≠ 0 → (I : Set L) = smoothMultipliers_2 L (𝓞 L) (aux_sym_198 L φ x) →
    ∀ s : aux_sym_3292, ∃ c ∈ I, 1 ≤ s.v (a c) * valuationEnnrealNnrealDef s (ψ φ) (ψ ∘ x)

def AuxNs912 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : AuxNs1953 L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), numberFieldRingHomAlgHomDef_13 m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def AuxNs3041 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g) (s : aux_sym_3292) w
  (n : ℕ) (d : L), s.AuxNs4698 a w → 1 < s.v (a d) * valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    numberFieldRingHomAlgHomDef_13 m fun L' _ _ j w' c =>
      @IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def AuxNs4351 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AuxNs1953 L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → auxDef_10208 m →
  (numberFieldRingHomAlgHomDef_13 m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    auxDef_326 m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef σ).toReal / 2) / finrank ℚ L)

def AuxNs4402 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → auxDef_10208 m →
  (∀ s : aux_sym_3292, ∃ d ∈ J, 1 ≤ s.v (a d) * valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    auxDef_326 m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef σ).toReal / 2) / finrank ℚ L + 1)

def AuxNs303 : Prop := numberFieldRingHomDef_7 fun K E _ _ _ _ _ _ _ a ψ => numberFieldRingHomDef_7 fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g') (c : aux_sym_7787) (H : ℝ), 0 < r → c ≠ 0 → m.AuxNs315 →
    m'.AuxNs315 → auxDef_10208 m → (∀ s : aux_sym_3292, s.v c * valuationEnnrealNnrealDef s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : aux_sym_7787 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.integralRingHomAlgHomDef (σ.comp b) ≤ m.integralRingHomAlgHomDef (σ.comp a) ^ r) →
      auxDef_326 m' H → auxDef_326 m (H / r + 1)

def AuxNs5233 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g),
  AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) → auxDef_10208 m

end aux_sym_5167.aux_sym_6953.Dual
