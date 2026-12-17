module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation11
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank12
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height AuxNs4886 Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def aux_sym_5201 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def AuxNs5872 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = aux_sym_5201 τ fun j => M * n j

def aux_sym_71 (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def AuxNs1177 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = aux_sym_5201 τ q ∧ ∀ l, aux_sym_5201 τ l ∈ Λ → ∃ n : ℤ, aux_sym_71 l q = n

abbrev AuxNs345 (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def AuxNs352 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (AuxNs345 g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = aux_sym_5201 τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra aux_sym_7787 ℂ]

def AuxNs1904 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := AuxNs1421 τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, ringHomComplexDef_4 (algebraMap aux_sym_7787 ℂ) (aux_sym_3667 M τ (aux_sym_5201 τ q)) y

def AuxNs3684 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (aux_sym_3667 M τ z c)) = κ • aux_sym_3667 M τ w

variable {E : Type} [Field E] [Algebra aux_sym_7787 E]

def intermediateFieldMvpolyMatrixDef (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : aux_sym_10374 g M → E) : Prop :=
  IntermediateField.adjoin aux_sym_7787 (Set.range x) = ⊤ ∧ x (aux_sym_5276 hM) = 1 ∧
    ∀ (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M)

def AuxNs1041 (τ : Matrix (Fin g) (Fin g) ℂ) (x : aux_sym_10374 g M → E) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ) : Prop :=
  ringHomComplexDef_4 (ev : E →+* ℂ) (aux_sym_3667 M τ z) x

structure aux_decl_827 (τ : Matrix (Fin g) (Fin g) ℂ) (x : aux_sym_10374 g M → E) (Θ : AuxNs3784 E (AuxNs345 g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, AuxNs1041 τ x z ev →
    AuxNs1041 τ x (z + aux_sym_5201 τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : AuxNs352 τ M (AuxNs5872 τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, aux_sym_71 (fun j => l j) (fun j => n j / M) = k

structure AuxNs1110 {K : Type} [Field K] (A : AuxNs6036 K) (a : K →+* aux_sym_7787) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.aux_decl_252 ((algebraMap aux_sym_7787 ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → AuxNs5872 τ 1 z
  high : ∀ z, AuxNs5872 τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  aux_sym_8187 : ∀ (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) h z, ∃ w, A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h (u z) = u w ∧ AuxNs3684 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def matrixLinearMapComplexDef_6 (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, AuxNs5872 W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ AuxNs1177 τ Λ (z (true, j))

omit [Algebra aux_sym_7787 ℂ]

def numberFieldFinrankRingHomDef_10 (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : aux_sym_10374 g R → L), ringHomComplexDef_4 i (matrixComplexDef_138 R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def matrixComplexDef_97 (P : ∀ [Algebra aux_sym_7787 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra aux_sym_7787 ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → AuxNs1904 τ → P g M hM τ

def matrixComplexDef_82 (P : ∀ [Algebra aux_sym_7787 ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra aux_sym_7787 E], (aux_sym_10374 g M → E) → Prop) : Prop := matrixComplexDef_97 fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra aux_sym_7787 E] (x : aux_sym_10374 g M → E), intermediateFieldMvpolyMatrixDef τ hM x → P g M hM τ E x

def AuxNs6179 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (E : Type) [Field E] [Algebra aux_sym_7787 E] [Countable E]
  (i : E →ₐ[aux_sym_7787] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[aux_sym_7787] ℂ, ∃ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, ∀ y, σ (i y) = i' y

def AuxNs5336 : Prop := matrixComplexDef_97 fun _ M _ τ => (∀ z, aux_sym_3667 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, aux_sym_3667 M τ z = κ • aux_sym_3667 M τ w) ↔ AuxNs5872 τ M (z - w)) ∧
  (∀ σ z, ∃ w, AuxNs3684 τ M σ z w) ∧ DenseRange (aux_sym_5201 τ) ∧ Function.Injective (aux_sym_5201 τ) ∧
  ∀ c, Differentiable ℂ (fun z => aux_sym_3667 M τ z c) ∧ ∃ z, aux_sym_3667 M τ z c ≠ 0

def AuxNs3850 : Prop := matrixComplexDef_97 fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → AuxNs1904 τ' →
  (∀ z, (∀ j, AuxNs5872 τ M (z j)) → AuxNs5872 τ' M' (T z)) →
    ∀ σ z w, (∀ j, AuxNs3684 τ M σ (z j) (w j)) → AuxNs3684 τ' M' σ (T z) (T w)

def AuxNs2959 : Prop := matrixComplexDef_97 fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra aux_sym_7787 E) (x : aux_sym_10374 g M → E), intermediateFieldMvpolyMatrixDef τ hM x

def AuxNs4317 : Prop := matrixComplexDef_82 fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[aux_sym_7787] ℂ, (∀ j, AuxNs1041 τ x (z j) (ev j)) ∧
    AuxNs348 (E := fun _ => E) ev

def AuxNs1781 : Prop := matrixComplexDef_82 fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
  (∀ aux_sym_6025, AuxNs1041 τ x z aux_sym_6025 → aux_sym_6025 = ev) ∧
  (∀ σ w, AuxNs3684 τ M σ z w ↔ AuxNs1041 τ x w ((σ : ℂ →ₐ[aux_sym_7787] ℂ).comp ev)) ∧
  (∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, AuxNs3684 τ M σ z z → σ a = a

def algHomDef_135 : Prop := matrixComplexDef_82 fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[aux_sym_7787] E,
  ∀ z ev, AuxNs1041 τ x z ev → AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t : E →ₐ[aux_sym_7787] E))

def auxDef_13703 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : aux_sym_10374 g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def AuxNs6817 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, aux_sym_3667 M τ (z + aux_sym_5201 τ fun j => n' j / M) (auxDef_13703 hM n) *
      aux_sym_3667 M τ z (auxDef_13703 hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        aux_sym_3667 M τ z (auxDef_13703 hM (n + n')) *
          aux_sym_3667 M τ (z + aux_sym_5201 τ fun j => n' j / M) (aux_sym_5276 hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = aux_sym_71 (fun j => n j / M) (fun j => l j) + k

def AuxNs3478 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x =>
  ∃ Θ : AuxNs3784 E (AuxNs345 g M), aux_decl_827 τ x Θ

def AuxNs6002 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x =>
  ∀ Θ : AuxNs3784 E (AuxNs345 g M), aux_decl_827 τ x Θ → Θ.algHomDef_7

def auxDef_264 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x =>
  ∀ Θ : AuxNs3784 E (AuxNs345 g M), aux_decl_827 τ x Θ → ∃ ν : E →ₐ[aux_sym_7787] E, ∀ a y, Θ.t a (ν y) = ν y

def AuxNs1670 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x => ∀ (Θ : AuxNs3784 E (AuxNs345 g M)) Λ G z
  (ev : E →ₐ[aux_sym_7787] ℂ) (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) w, aux_decl_827 τ x Θ → AuxNs352 τ M Λ G → AuxNs1041 τ x z ev →
    AuxNs3684 τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def AuxNs4133 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x => ∀ (Θ : AuxNs3784 E (AuxNs345 g M))
  (Λ : AddSubgroup (Fin g → ℂ)), aux_decl_827 τ x Θ → (∀ z ∈ Λ, AuxNs5872 τ 1 z) → (∀ z, AuxNs5872 τ M z → z ∈ Λ) →
    ∃ G G', Θ.auxDef_5329 G G' ∧ AuxNs352 τ M (· ∈ Λ) G ∧ AuxNs352 τ M (AuxNs1177 τ Λ) G'

def AuxNs1008 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.auxDef_212 ∧ ∀ P : A.aux_decl_252 i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.auxDef_212 →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.schemeRingHomDef_20 σ h P = P ↔ σ.comp ψ = ψ

def AuxNs2427 : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra aux_sym_7787 F] (a : L →+* aux_sym_7787) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap aux_sym_7787 F).comp a → IntermediateField.adjoin aux_sym_7787 (Set.range ψ) = ⊤ → AuxNs3603 a ψ

def AuxNs2208 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x => ∀ (Θ : AuxNs3784 E (AuxNs345 g M)) (K : Type)
  [Field K] [NumberField K] (A : AuxNs6036 K) (a : K →+* aux_sym_7787) (m : ℕ) u G (F : Type) [Field F] [Algebra aux_sym_7787 F]
  (j : F →ₐ[aux_sym_7787] E), aux_decl_827 τ x Θ → AuxNs1110 A a τ m u → m ∣ M → AuxNs352 τ M (· ∈ u.ker) G →
    Θ.algHomDef_87 G j → ∃ ψ : A.auxDef_212 →+* F, AuxNs3603 a ψ

def AuxNs6306 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x => ∀ (Θ : AuxNs3784 E (AuxNs345 g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (AuxNs345 g M)) (F : J → IntermediateField aux_sym_7787 E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra aux_sym_7787 Ψ] (x' : aux_sym_10374 g' R → Ψ), aux_decl_827 τ x Θ → (∀ j, AuxNs352 τ M (Λ j) (G j)) →
  (∀ j, Θ.algHomDef_87 (G j) (F j).val) → Even R → AuxNs1904 W → intermediateFieldMvpolyMatrixDef W hR x' →
  (∀ z, AuxNs5872 W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[aux_sym_7787] Ψ,
    AuxNs348 (E := fun j => F j) i ∧ IntermediateField.adjoin aux_sym_7787 (⋃ j, Set.range (i j)) = ⊤

def AuxNs1820 : Prop := matrixComplexDef_82 fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* aux_sym_7787) (y : aux_sym_10374 g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (ψ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* E),
    ringHomComplexDef_4 ((algebraMap aux_sym_7787 ℂ).comp a) (matrixComplexDef_138 M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    mvpolyMatrixIdealDef_3 L ((algebraMap aux_sym_7787 ℂ).comp a) τ M ∧ mvpolyMatrixRingHomDef_8 L ((algebraMap aux_sym_7787 ℂ).comp a) τ M F ρ ∧
    AuxNs3603 a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (auxDef_13540 hM ρ c) = x c

def ringHomAlgHomComplexDef_11 {F : Type} [Field F] [Algebra aux_sym_7787 F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  AuxNs19 φ₀ x₀ ∧ AuxNs769 φ₀ x₀ ∧ ∀ φ x, (AuxNs19 φ x →
    ∃ c : aux_sym_7787, aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * φ₀) x₀) ∧ ∀ c : aux_sym_7787, AuxNs146 aux_sym_7787 x → φ ≠ 0 →
      aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * φ₀) x₀ →
        ∀ σ : aux_sym_7787 →+* ℂ, ringHomComplexEnnrealDef σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ₀ x₀

def AuxNs5633 : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ matrixComplexDef_82 fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), ringHomAlgHomComplexDef_11 φ₀ x₀

def algHomDef_234 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] (a : E →ₐ[aux_sym_7787] F)
  (j : F →ₐ[aux_sym_7787] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), ringHomAlgHomComplexDef_11 φ₀ x₀ → ringHomAlgHomComplexDef_11 (a φ₀) (a ∘ x₀)

def AuxNs2736 : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  ringHomAlgHomComplexDef_11 φ₀ x₀ → ∃ m : AuxNs1953 L K g, m.AuxNs315 ∧ ∀ m' : AuxNs1953 L K g,
    m'.AuxNs315 ↔ ∃ a : L, m'.kaehlerAlgHomCoeffDef L K = algebraMap L K a • m.kaehlerAlgHomCoeffDef L K

def intermediateFieldNumberFieldMatrixDef (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ aux_sym_7787) [NumberField K] (A : AuxNs6036 K),
    ∃ (_ : Algebra aux_sym_7787 ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      AuxNs1904 τ ∧ AuxNs1904 W ∧ AuxNs1110 A (algebraMap K aux_sym_7787) τ m u ∧ matrixLinearMapComplexDef_6 τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) → numberFieldFinrankRingHomDef_10 W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def aux_sym_183 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : AuxNs6036 K) (a : K →+* aux_sym_7787) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  AuxNs1904 τ → AuxNs1904 W → AuxNs1110 A a τ m u → matrixLinearMapComplexDef_6 τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra aux_sym_7787 F) (_ : Algebra aux_sym_7787 Ψ) (ψ : A.auxDef_212 →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : aux_sym_10374 (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : aux_sym_7787),
      AuxNs3603 a ψ ∧ ringHomAlgHomComplexDef_11 φ₀ x₀ ∧ intermediateFieldMvpolyMatrixDef W hR x' ∧ AuxNs19 φ₁ x₁ ∧ AuxNs769 φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : aux_sym_3292, s.v c * valuationEnnrealNnrealDef s φ₁ x₁ ≤ valuationEnnrealNnrealDef s φ₀ x₀ ^ 8) ∧
      ∀ σ : aux_sym_7787 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ₁ x₁ ≤ ringHomComplexEnnrealDef σ φ₀ x₀ ^ 8

def aux_sym_270 : Prop := ∀ (K : IntermediateField ℚ aux_sym_7787) [NumberField K] (A : AuxNs6036 K),
  (A.dim = 0 → A.matrixRingHomComplexDef_12 ∧ Function.Surjective (algebraMap K A.auxDef_212)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.algHomDef_122 w

end aux_sym_5167.aux_sym_6953.Dual
