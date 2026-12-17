import Proofs.IntermediateField.IntermediateFieldDerivationKaehler17

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 NumberField Module Height IntermediateField

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def auxDef_169 (X : AuxNs400 L K) (n : ℕ) (y : Fin (X.M + 1) → L) : Prop := ∃ (b : _) (σ : Fin n → Fin (X.M + 1)), y b ≠ 0 ∧
  ∀ i, ∃ (s : MvPolynomial (Fin (X.M + 1)) L) (r : Fin n → MvPolynomial (Fin (X.M + 1)) L),
    aeval (fun a => y a / y b) s ≠ 0 ∧
      aeval (fun a => X.x a / X.x b) (s * (.X i - C (y i / y b)) - ∑ j, r j * (.X (σ j) - C (y (σ j) / y b))) = 0

def aux_decl_842 (X : AuxNs400 L K) (F : Type) [Field F] [Algebra F L] : Subfield K :=
  Subfield.closure (Set.range (algebraMap L K ∘ algebraMap F L) ∪ Set.range X.x)

def AuxNs5605 (X : AuxNs400 L K) {F : Type} [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F)
    (y : Fin (X.M + 1) → F) : Prop := (∀ a ∈ aux_decl_842 X F, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧
  ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → H.IsHomogeneous e →
    aeval (algebraMap F L ∘ y) H ≠ 0 → aeval X.x G / aeval X.x H ∈ aux_decl_842 X F → ∃ h : aeval X.x G / aeval X.x H ∈ A,
      algebraMap F L (φ ⟨_, h⟩) = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H

def derivationIdealRingHomDef_3 : Prop := ∀ (n : ℕ) (F R : Type) [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R] [Algebra F R]
  (ev : R →ₐ[F] F) (t : Fin n → R) (D : Fin n → Derivation F R R), (∀ a, ev a ≠ 0 → IsUnit a) →
  (∀ a, ev a = 0 ↔ a ∈ Ideal.span (Set.range t)) → (∀ a i, D a (t i) = if a = i then 1 else 0) → IsDomain R ∧
    ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K], ∃ (A : Subring K) (φ : A →+* F),
      (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ a, ∃ h : algebraMap R K a ∈ A, φ ⟨_, h⟩ = ev a

def auxDef_2388 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (y : Fin (X.M + 1) → L) b
  (P : MvPolynomial (Fin (X.M + 1)) L), auxDef_6025 X y → y b ≠ 0 → aeval (fun a => X.x a / X.x b) P = 0 →
    aeval (fun a => y a / y b) P = 0

def AuxNs46 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg2 L K n → auxDef_92 X → auxDef_6025 X y → auxDef_169 X n y

def mvpolyRingHomSubringDef_2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), HasTrdeg2 L K n → auxDef_6025 X y → auxDef_169 X n y → ∃ (A : Subring K) (φ : A →+* L),
    (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
      H.IsHomogeneous e → aeval y H ≠ 0 → ∃ h : aeval X.x G / aeval X.x H ∈ A, φ ⟨_, h⟩ = aeval y G / aeval y H

def mvpolyLinearMapAlgHomDef_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (N : ℕ) (x : Fin N → K), ∃ A : Finset L,
  ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (φ : L →ₗ[F] F)
    (G : MvPolynomial (Fin N) L) (G' : MvPolynomial (Fin N) F), (∀ d, G'.coeff d = φ (G.coeff d)) → aeval x G = 0 →
      aeval x (MvPolynomial.map (algebraMap F L) G') = 0

def ringHomAlgHomSubringDef_4 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K), auxDef_92 X →
  ∃ A : Finset L, ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) →
    ∀ y : Fin (X.M + 1) → F, auxDef_6025 X (algebraMap F L ∘ y) → ∃ (B : Subring K) (φ : B →+* F), AuxNs5605 X B φ y

def AuxNs340 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (s : Set K) (T : Finset K), ∃ A : Finset L,
  ∀ (k : Type) [Field k] [Algebra k L] [Algebra k K] [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) →
    ∀ a ∈ T, (a ∈ adjoin L s → a ∈ adjoin k s) ∧ (IsAlgebraic (adjoin L s) a → IsAlgebraic (adjoin k s) a)

def intermediateFieldMvpolyRingHomDef_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (E : IntermediateField L K)
  (Y : AuxNs400 L E) (G₀ : Finset E), ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L),
      auxDef_6025 X (algebraMap F L ∘ y) → AuxNs5605 X A φ y → mvpolyDef_2 X Y y Q → aeval Q G ≠ 0 → Q 0 ≠ 0 ∧
        (∀ a ∈ G₀, (a : K) ∈ aux_decl_842 X F → (a : K) ∈ A) ∧
          ∀ i, (Y.x i : K) ∈ aux_decl_842 X F → ∃ h : (Y.x i : K) ∈ A, Q i = Q 0 * algebraMap F L (φ ⟨_, h⟩)

def numberFieldPlaceFinrankDef_77 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)), ∃ T : Finset F,
  ∑ c ∈ T, logHeight₁ c ≤ finrank ℚ F * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ∧
    ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [Algebra F L] (X : AuxNs400 L K) (Δ : AuxNs4000 X) y,
      numberFieldPlaceIdealDef_6 Δ S y → AuxNs4708 Δ T y

def intermediateFieldMvpolyFinsetDef : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (p m : ℕ) (E : IntermediateField L K) (Y : AuxNs400 L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  auxDef_92 X → HasTrdeg2 L E p → Δ.algHomDef_213 m (fun a => (τ a : K)) (fun i => (f i : K)) →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      AuxNs3113 X Y G {y | AuxNs4708 Δ T y}

def mvpolyDef_284 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : AuxNs400 L K) (E : IntermediateField L K)
  (Y : AuxNs400 L E) (p g : ℕ) (G : MvPolynomial (Fin (Y.M + 1)) L) (F : Type) [Field F] [Algebra F L]
  (P : Set (Fin (X.M + 1) → F)), 0 < p → HasTrdeg2 L E p → G.IsHomogeneous g → aeval Y.x G ≠ 0 → AuxNs3113 X Y G P →
    ¬ IsDense X P

def AuxNs228 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X X' : AuxNs400 L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
  IsDense X {y : Fin (X.M + 1) → F | auxDef_6025 X (algebraMap F L ∘ y)} → ∃ F' : IntermediateField ℚ L,
    (⊤ : IntermediateField ℚ F').FG ∧ IsDense X' {y : Fin (X'.M + 1) → F' | auxDef_6025 X' (algebraMap F' L ∘ y)}

def algHomDef_242 : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (X : AuxNs400 ℚ K) (Δ : AuxNs4000 X),
  Δ.level = 2 ∧ (∀ j, Δ.weight j = 1) ∧ auxDef_6863 Δ 1 ∧ ¬ intermediateFieldDef_12 Δ ∧
    IsDense X {y : Fin (X.M + 1) → ℚ | auxDef_6025 X (algebraMap ℚ ℚ ∘ y)}

end aux_sym_5167.AuxNs4562
