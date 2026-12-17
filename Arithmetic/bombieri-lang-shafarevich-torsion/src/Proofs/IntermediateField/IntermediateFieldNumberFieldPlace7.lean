import Proofs.Scheme.SchemeIntermediateFieldNumberField9

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 IntermediateField aux_sym_7646.B

namespace aux_sym_7646.D

section Defs
variable {E K ι μ : Type} [Field E] [CharZero E] [Field K] [CharZero K] {s p : ℕ}

def AuxNs4126 (x : ι → E) (y : ι → K) : Prop := ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0

def aux_sym_8606 (ψ : Fin s → MvPolynomial ι ℚ) (O : ValuationSubring K) (y : ι → K) : Prop :=
  (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1

def ringHomSubalgebraDef (B : Subalgebra ℚ E) (ev : E → K) : Prop := ∃ φ : B →+* K, ∀ u : B, ev u = φ u

def AuxNs998 (B : Subalgebra ℚ E) (ev : E → K) (T : Finset E) : Prop := ∀ g ∈ T, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0

def AuxNs1402 (τ : Fin p → E) (z : E) : Prop := IsAlgebraic (adjoin ℚ (Set.range τ)) z

def numberFieldPlaceFinrankDef_76 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ r : ℕ, ∃ (T₀ T₁ : Finset E) (c : ℝ),
  (∀ z ∈ T₀, AuxNs1402 τ z) ∧ ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (B₀ : Subalgebra ℚ E) (h_step_6852 : E → F),
    finrank ℚ F ≤ r → 0 < M → (T₀ : Set E) ⊆ B₀ → ringHomSubalgebraDef B₀ h_step_6852 → (∀ w : FinitePlace F, w (M : F) = 1 →
      ∃ (B : Subalgebra ℚ E) (ev : E → F), ringHomSubalgebraDef B ev ∧ AuxNs998 B ev T₁ ∧ (∀ z ∈ T₀, z ∈ B ∧ ev z = h_step_6852 z) ∧
        (∀ i, x i ∈ B ∧ w (ev (x i)) ≤ 1) ∧ ∃ l, w (aeval (ev ∘ x) (ψ l)) = 1) →
    ∀ a, Height.logHeight₁ (h_step_6852 (τ a)) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

def intermediateFieldMvpolyFinsetDef_4 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ (K : Type) [Field K] [CharZero K]
  (T : Finset K), (⊤ : IntermediateField ℚ K).FG → ∃ (q : ℕ) (u : MvPolynomial ι ℚ) (w : Fin p ⊕ Fin q → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ (∀ a, aeval x (w (.inl a)) = aeval x u * τ a) ∧ (∀ i, AuxNs1402 τ (aeval x (w i) / aeval x u)) ∧
      {v : Fin p ⊕ Fin q → K | ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y, AuxNs4126 x y ∧ aeval y u ≠ 0 ∧ aux_sym_8606 ψ O y ∧
        ∀ i, aeval y (w i) = aeval y u * v i}.Finite

def aux_sym_8472 (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (γ : μ → K) (y : ι → K) (i : ι) : K := aeval (Sum.elim γ y) (a i)

structure MvpolyEvalStruct2 (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) : Prop where
  one : ∃ e : μ → ℚ, ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), aux_sym_8472 a (Rat.cast ∘ e) y = y
  dense : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0
  good : ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (y : ι → K), (2 : K)⁻¹ ∈ O → aux_sym_8606 ψ O y →
    ∀ γ ∈ Γ, aux_sym_8606 ψ O (aux_sym_8472 a (Rat.cast ∘ γ) y)

def mvpolyFinsetDef_15 (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) (T : Finset K)
    (S : Set (ι → K)) : Prop := (∀ y ∈ S, (∀ γ ∈ Γ, aux_sym_8472 a (Rat.cast ∘ γ) y ∈ S) ∧ ∀ y' ∈ S, ∃ γ, y' = aux_sym_8472 a γ y) ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y ∈ S, aux_sym_8606 ψ O y

end Defs

def ringHomDef_72 : Prop := ∀ (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
  (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring E, Over ℚ O → derivationSumDef_8 ℚ O Set.univ (j ∘ τ) (j ∘ π)) →
    (∀ I, AuxNs1402 τ (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → derivationSumDef_8 ℚ O Set.univ τ π

def derivationSubalgebraFinsetDef_2 : Prop := intermediateFieldMvpolyAevalDef_11 fun E _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → E) (T₀ T₁ : Finset E), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ) ∧ ∀ c, AuxNs1402 τ (δ c (z l))) ∧ (∀ g ∈ T₀, AuxNs1402 τ g) ∧ (∀ I, AuxNs1402 τ (π I)) ∧
    ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F] (ev : E → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F)
      (a) (Λ : ℝ), (T₀ : Set E) ⊆ B → ringHomSubalgebraDef B ev → 1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t)) ≤ Λ ^ m ∧ (AuxNs998 B ev T₁ → v M₀ = 1 → (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (aux_sym_62 τ a) * aux_decl_828 (ev ∘ π) t) ≤ 1))

def auxDef_7014 : Prop := intermediateFieldMvpolyAevalDef_11 fun _ _ _ _ _ _ _ _ x ψ τ _ => numberFieldPlaceFinrankDef_76 x ψ τ

def auxDef_12470 (Q : ∀ (E ι : Type) [Field E] [CharZero E] (s p _m : ℕ) (_ : ι → E) (_ : Fin s → MvPolynomial ι ℚ)
    (_ : Fin p → E) (_ : E), Prop) : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p m : ℕ) (x : ι → E)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) (f : E), adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring E, Over ℚ O → ∃ ρ, Frame ℚ O {z | aux_sym_8606 ψ O x → O.valuation z = 1} τ ρ ∧
    ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O) → Q E ι s p m x ψ τ f

def derivationMatrixDetDef_18 : Prop := auxDef_12470 fun E _ _ _ _ p m x ψ τ f => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (c M₀ : ℕ) (u : Fin c → Fin p → E) (J : Fin c → E) (T₀ T₁ : Finset E),
    0 < M₀ ∧ AuxNs1402 τ f ∧ (∀ j, J j = (Matrix.of fun a i => δ a (u j i) / u j i).det ∧ J j ≠ 0 ∧
      ∀ i, u j i ∈ adjoin ℚ (Set.range τ)) ∧ (∀ g ∈ T₀, AuxNs1402 τ g) ∧ ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F]
      (ev : E → F) (v : AbsoluteValue F ℝ), (T₀ : Set E) ⊆ B → ringHomSubalgebraDef B ev →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j, ∀ a, v (ev f * ev (aux_sym_62 τ a)) ≤ M₀ * v (ev (J j)) ^ m) ∧ (IsNonarchimedean v →
        (∃ j, ∀ a, v (M₀ * (ev f * ev (aux_sym_62 τ a))) ≤ v (ev (J j)) ^ m) ∧ (AuxNs998 B ev T₁ → v M₀ = 1 →
        (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → ∃ (j : _) (ξ : F),
          (v ξ < 1 ∨ ξ = 1 ∧ ∀ i, v (ev (u j i)) = 1) ∧ ∀ a, v (ev f * ev (aux_sym_62 τ a)) ≤ v (ev (J j) * ξ) ^ m))

def auxDef_12995 : Prop := auxDef_12470 fun _ _ _ _ _ _ _ x ψ τ _ => numberFieldPlaceFinrankDef_76 x ψ τ

def numberFieldFinrankSubalgebraDef : Prop := ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (τ : Fin p → E) (T : Finset E), (∀ z ∈ T, AuxNs1402 τ z) →
  ∃ (T' : Finset E) (c : ℝ), T ⊆ T' ∧ (∀ a, τ a ∈ T') ∧ (∀ z ∈ T', AuxNs1402 τ z) ∧ 0 ≤ c ∧ ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ E) (ev : E → F), (T' : Set E) ⊆ B → ringHomSubalgebraDef B ev →
      ∀ z ∈ T', Height.logHeight₁ (ev z) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (ev (τ a)))

def intermediateFieldNumberFieldFinrankDef : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ∃ (r q : ℕ) (t : Fin q → K),
  IsTranscendenceBasis ℚ t ∧ ∀ (κ : Type) [Finite κ] (C : ℝ), {σ : κ → K | ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ K) (ev : K → F), finrank ℚ F ≤ r → ringHomSubalgebraDef B ev → (∀ T, AuxNs998 B ev T) → (∀ j, t j ∈ B) → (∀ i, σ i ∈ B) →
      ∀ i, Height.logHeight₁ (ev (σ i)) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ j, Height.logHeight₁ (ev (t j)))}.Finite

def mvpolyDef_130 : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p : ℕ) (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → numberFieldPlaceFinrankDef_76 x ψ τ → intermediateFieldMvpolyFinsetDef_4 x ψ τ

def auxDef_237 {N : ℕ} (g : Matrix (Fin N) (Fin N) ℚ) : Prop := ∃ g', g * g' = 1 ∧
  ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}

def aux_sym_10739 (N q : ℕ) : Set (Fin N × Fin N ⊕ Fin q × Fin q → ℚ) :=
  {γ | auxDef_237 (Matrix.of fun i j => γ (.inl (i, j))) ∧ auxDef_237 (Matrix.of fun i j => γ (.inr (i, j)))}

def mvpolyEvalDef_36 : Prop := ∀ (N q : ℕ) (P : MvPolynomial (Fin N × Fin N ⊕ Fin q × Fin q) ℚ),
  (∀ γ ∈ aux_sym_10739 N q, eval γ P = 0) → P = 0

def intermediateFieldMvpolyFinsetDef_5 (Q : ∀ (μ ι K : Type) [Field K] [CharZero K] (s : ℕ) (_ : ι → MvPolynomial (μ ⊕ ι) ℚ)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Set (μ → ℚ)) (_ : Finset K), Prop) : Prop := ∀ (μ ι K : Type) [Fintype ι] [Field K]
  [CharZero K] (s : ℕ) a ψ Γ T, MvpolyEvalStruct2 a ψ Γ → (⊤ : IntermediateField ℚ K).FG → Q μ ι K s a ψ Γ T

def mvpolyAevalDef_11 : Prop := intermediateFieldMvpolyFinsetDef_5 fun _ ι K _ _ _ a ψ Γ T => ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (x : ι → E)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → intermediateFieldMvpolyFinsetDef_4 x ψ τ → ∃ (u₁ u : MvPolynomial ι ℚ)
    (w : Fin p → MvPolynomial ι ℚ), aeval x (u₁ * u) ≠ 0 ∧ (∀ i, aeval x (w i) = aeval x u * τ i) ∧
      {v : Fin p → K | ∃ S, mvpolyFinsetDef_15 a ψ Γ T S ∧ (∀ y ∈ S, AuxNs4126 x y) ∧ ∃ y ∈ S, aeval y (u₁ * u) ≠ 0 ∧
        ∀ i, v i = aeval y (w i) / aeval y u}.Finite

def auxDef_6096 : Prop := intermediateFieldMvpolyFinsetDef_5 fun _ ι K _ _ _ a ψ Γ T => ∀ (X : Type) (aux_sym_7730 : (ι → K) → Prop) (R : (ι → K) → X → Prop),
  (∀ (E : Type) [Field E] [CharZero E] (x : ι → E), adjoin ℚ (Set.range x) = ⊤ →
    (∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ y, AuxNs4126 x y → aeval y u ≠ 0 → ¬ aux_sym_7730 y) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      intermediateFieldMvpolyFinsetDef_4 x ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval x (w i) = aeval x u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset X, ∀ y, AuxNs4126 x y → aeval y (u * u₀) ≠ 0 →
          aux_sym_7730 y → (∀ i, v i = aeval y (w i) / aeval y u₀) → ∃ z ∈ c, R y z) →
  ∃ c : Finset X, ∀ S, mvpolyFinsetDef_15 a ψ Γ T S → (∀ y ∈ S, aux_sym_7730 y) → ∃ y ∈ S, ∃ z ∈ c, R y z

end aux_sym_7646.D
