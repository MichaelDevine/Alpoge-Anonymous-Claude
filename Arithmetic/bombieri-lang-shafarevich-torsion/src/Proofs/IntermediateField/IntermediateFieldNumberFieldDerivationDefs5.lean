import Proofs.NumberField.NumberFieldDerivationMvpoly17

noncomputable section

open MvPolynomial NumberField Topology aux_sym_4033
open Filter hiding map

namespace aux_sym_7646

structure aux_sym_371 (s N n d a b : ℕ) (θ : aux_sym_318 N (AuxStruct7 s N d)) where
  P : ∀ (L : Type) [Field L], aux_sym_6570 s N L → Prop
  basic : ∀ (L : Type) [Field L] (F : aux_sym_6570 s N L), P L F →
    auxDef_4469 d F ∧ auxDef_2101 n d a b (aux_sym_6351 d F) ∧ ∃ I, (aux_decl_537 I F).det ≠ 0
  move : ∀ (L : Type) [Field L] [CharZero L] (F : aux_sym_6570 s N L) (g : GL (Fin N) L), P L F → P L (aux_sym_6299 g.val F)
  field : ∀ (K L : Type) [Field K] [CharZero K] [Field L] (φ : K →+* L) (F : aux_sym_6570 s N K), P L (map φ F) ↔ P K F
  aux_sym_7162 : ∀ (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E] [IsFractionRing A E]
    (F : aux_sym_6570 s N A), auxDef_4469 d F → ringHomDef_177 A fun L _ φ => CharZero L → P L (map φ F) → P E (map (algebraMap A E) F)
  inj : ∀ (p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : aux_sym_6570 s N E)
    (δ₀ : Fin p → Derivation k E E), P E F₀ → (∀ (v : Fin p → E) Y, derivationCoeffSumDef (∑ i, v i • δ₀ i) F₀ = mvpolyMatrixSumDef_6 Y F₀ → v = 0) →
    ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E) (F : aux_sym_6570 s N A) (δ : Fin p → Derivation k A A), A.FG → T ⊆ A →
      map (A.val : A →+* E) F = F₀ → (∀ i (x : A), (δ i x : E) = δ₀ i x) →
        ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => derivationRingHomAlgHomDef_9 d θ F φ (δ i)

def derivationAlgHomComplexDef_5 : Prop := ∀ (p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), ∃ (r : ℝ) (Φ : (Fin 1 → ℂ) → A →ₐ[k] ℂ), 0 < r ∧
    Φ 0 = φ ∧ ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y => Φ y x) 0 (fun _ => 1) = ∑ i, v i * φ (δ i x)

def auxDef_14060 : Prop := ∀ (s N n d a b p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (F : aux_sym_6570 s N A)
  (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), auxDef_2101 n d a b (aux_sym_6351 d F) → IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) → aux_decl_738 n d a b U (fun y => aux_sym_10091 (Φ y : A →+* ℂ) (aux_sym_6351 d F)) ∧
    ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) (y v : Fin p → ℂ),
      (∀ x, fderiv ℂ (fun y' => Φ y' x) y v = ∑ i, c i * Φ y (δ i x)) →
        aux_sym_2737 d (fun y => aux_sym_10091 (Φ y : A →+* ℂ) (aux_sym_6351 d F)) y v = ∑ i, c i • aux_sym_10091 (Φ y : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F))

def complexDef_9 : Prop := ∀ (N n d a b : ℕ) (J : Type) (c R : ℝ) (θ : aux_sym_318 N J) (G : (Fin 1 → ℂ) → J → aux_sym_7951 N),
  ComplexNormStruct3 n d a b c θ → 0 < R → aux_decl_738 n d a b (Metric.ball 0 R) G → c * ‖aux_sym_5344 d θ G 0 fun _ => 1‖ ^ 2 ≤ 2 / R ^ 2

def aux_sym_368 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (F : aux_sym_6570 s N A), ComplexNormStruct3 n d a b c θ →
  auxDef_2101 n d a b (aux_sym_6351 d F) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => derivationRingHomAlgHomDef_9 d θ F φ (δ i)) → derivationMatrixDetDef_4 δ (aux_sym_18 d θ δ F)

def derivationComplexDef_3 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : aux_sym_6570 s N A) (g : GL (Fin N) A),
  ComplexNormStruct3 n d a b c θ → auxDef_4469 d F → auxDef_2101 n d a b (aux_sym_6351 d F) → auxDef_2101 n d a b (aux_sym_6351 d (aux_sym_6299 g.val F)) →
    aux_sym_18 d θ δ (aux_sym_6299 g.val F) = aux_sym_18 d θ δ F

def matrixDetComplexDef_66 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (e : AuxNs5078 s N (N - (n + 1)) d),
  ComplexNormStruct3 n d a b c θ → ∃ (u u' : ℕ) (B : ℝ), ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : aux_sym_6570 s N A) (φ : A →ₐ[k] ℂ) (l : Fin e.t) (R : ℝ),
    auxDef_4469 d F → auxDef_2101 n d a b (aux_sym_6351 d F) → 1 ≤ R → (∀ α, ‖φ (F.coeff α)‖ ≤ R) →
      aux_sym_18 d θ δ F φ * ‖φ (mvpolyRingHomCoeffDef F (e.φ l) ^ u')‖ ^ 2 ≤
        B * R ^ (2 * u) * ∑ α : Fin p → finsetSumDef_19 s N d, ‖φ (Matrix.of fun i j => δ i (F.coeff (α j).1)).det‖ ^ 2

def auxDef_5298 : Prop := ∀ (s N n d a b : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (k A' A ι : Type) [Field k] [Algebra k ℂ]
  [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι] (y : ι → A')
  (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (F : aux_sym_6570 s N A),
  ComplexNormStruct3 n d a b c θ → Algebra.adjoin k (Set.range y) = ⊤ → D' e = e * u →
  (∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) → auxDef_2101 n d a b (aux_sym_6351 d F) →
    ∃ (m : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖derivationRingHomAlgHomDef_9 d θ F φ D‖ ≤ B * R ^ m

def AuxNs1271 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (k E : Type) [Field k] [Algebra k ℂ]
  [Field E] [Algebra k E] (F₀ : aux_sym_6570 s N E), ComplexNormStruct3 n d a b c θ → auxDef_2101 n d a b (aux_sym_6351 d F₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (F : aux_sym_6570 s N A), derivationSubalgebraDef_7 T A' e D → A' ≤ A →
    e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
        ∀ φ : A →ₐ[k] ℂ, aux_sym_18 d θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def derivationAlgHomSubalgebraDef_2 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → derivationMatrixDetDef_4 δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (aux_sym_62 τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def auxDef_6393 (Q : ∀ (s N n d : ℕ), (∀ (L : Type) [Field L], aux_sym_6570 s N L → Prop) → Prop) : Prop :=
  ∀ (s N n d a b : ℕ) (c : ℝ) (θ : aux_sym_318 N (AuxStruct7 s N d)) (𝒞 : aux_sym_371 s N n d a b θ), ComplexNormStruct3 n d a b c θ → Q s N n d 𝒞.P

def Core : Prop := auxDef_6393 fun s N n d P => ∀ (p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  [Finite J] (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : aux_sym_6570 s N E) (h : J → GL (Fin N) E), 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) → P E F →
  (∀ (D : Derivation k E E) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → D = 0) →
    ∃ (m : ℕ) (t : E), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (t * aux_sym_62 τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, AuxNs6688 (N - (n + 1)) d O (aux_sym_6299 (h j).val F) → ∃ α : Fin p → aux_sym_384 s N →₀ ℕ,
        O.valuation (t * aux_sym_62 τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((aux_sym_6299 (h j).val F).coeff (α b))).det ^ m

def derivationMatrixDetDef_9 : Prop := auxDef_6393 fun s N n d P => ∀ (p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L]
  [Finite J] (τ : Fin p → L) (F : aux_sym_6570 s N L) (h : J → GL (Fin N) L), 0 < p → AlgebraicIndependent k τ → P L F →
  (∀ (D : Derivation k L L) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derivationCoeffSumDef D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (t : L), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * aux_sym_62 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, AuxNs6688 (N - (n + 1)) d O (aux_sym_6299 (h j).val F) →
        ∃ (α : Fin p → aux_sym_384 s N →₀ ℕ) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * aux_sym_62 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((aux_sym_6299 (h j).val F).coeff (α b))

def AuxNs1184 : Prop := auxDef_6393 fun s N n d P => ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : aux_sym_6570 s N K) (𝒯 : Set (Set K)), P K F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → auxDef_105 (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin N) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O

def AuxNs3918 : Prop := ∀ (s N d p : ℕ) (K : Type) [Field K] [CharZero K] (x : finsetSumDef_19 s N d → K) (τ : Fin p → K)
  (g : GL (Fin N) (AlgebraicClosure K)) (Q : (aux_sym_384 s N →₀ ℕ) → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (finsetSumDef_19 s N d) ℚ) (w : Fin p → MvPolynomial (finsetSumDef_19 s N d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) (sumDef_192 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : finsetSumDef_19 s N d → F) (H : ℝ), Module.finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, AuxNs32 H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
        ∀ α, AuxNs32 (c * H ^ c) ((aux_sym_6299 h.val (map (algebraMap F L) (sumDef_192 y))).coeff α)

def intermediateFieldNumberFieldMvpolyDef_5 : Prop := ∀ (ι : Type) [Finite ι] (Q : ℕ → ∀ (F : Type) [Field F] [NumberField F], (ι → F) → Prop),
  (∀ c c', c ≤ c' → ∀ (F : Type) [Field F] [NumberField F] y, Q c F y → Q c' F y) →
  (∀ (K : Type) [Field K] [CharZero K] (x : ι → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
    ∃ (u : MvPolynomial ι ℚ) (c : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → Q c F y) →
    ∃ c, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), Q c F y

def AuxStruct92 : Prop := auxDef_6393 fun s N n d P => ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : aux_sym_6570 s N K), 0 < M → P K F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → AuxNs6688 (N - (n + 1)) d O F) → numberFieldFinrankAlgHomDef_33 c M F

def auxDef_10248 : Prop := ∀ (s N n d a b : ℕ) (θ : aux_sym_318 N (AuxStruct7 s N d)), mvpolyComplexEvalDef_27 n d a b θ →
  ∃ 𝒞 : aux_sym_371 s N n d a b θ, ∀ (L : Type) [Field L] (F : aux_sym_6570 s N L), 𝒞.P L F ↔ AuxNs2921 n d a b F

end aux_sym_7646
