import Proofs.PolynomialRings.BPolynomialRingsStruct240

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces IntermediateField ProjectiveVarieties.B

namespace ProjectiveVarieties.D

section Defs
variable {E K ι μ : Type} [Field E] [CharZero E] [Field K] [CharZero K] {s p : ℕ}

def ConvexMeasureNs1308 (x : ι → E) (y : ι → K) : Prop := ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0

def CoreArithmeticNs3170 (ψ : Fin s → MvPolynomial ι ℚ) (O : ValuationSubring K) (y : ι → K) : Prop :=
  (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1

def IsPolynomialRingsExistsPred234 (B : Subalgebra ℚ E) (ev : E → K) : Prop := ∃ φ : B →+* K, ∀ u : B, ev u = φ u

def CoreArithmeticNs518 (B : Subalgebra ℚ E) (ev : E → K) (T : Finset E) : Prop := ∀ g ∈ T, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0

def AbelianHeightsNs112 (τ : Fin p → E) (z : E) : Prop := IsAlgebraic (adjoin ℚ (Set.range τ)) z

def IsFinPlaceFinrankMvpolyExistsPred (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ r : ℕ, ∃ (T₀ T₁ : Finset E) (c : ℝ),
  (∀ z ∈ T₀, AbelianHeightsNs112 τ z) ∧ ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (B₀ : Subalgebra ℚ E) (h_step_hyp_7790 : E → F),
    finrank ℚ F ≤ r → 0 < M → (T₀ : Set E) ⊆ B₀ → IsPolynomialRingsExistsPred234 B₀ h_step_hyp_7790 → (∀ w : FinitePlace F, w (M : F) = 1 →
      ∃ (B : Subalgebra ℚ E) (ev : E → F), IsPolynomialRingsExistsPred234 B ev ∧ CoreArithmeticNs518 B ev T₁ ∧ (∀ z ∈ T₀, z ∈ B ∧ ev z = h_step_hyp_7790 z) ∧
        (∀ i, x i ∈ B ∧ w (ev (x i)) ≤ 1) ∧ ∃ l, w (aeval (ev ∘ x) (ψ l)) = 1) →
    ∀ a, Height.logHeight₁ (h_step_hyp_7790 (τ a)) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

def MvpolyPolyAbsStruct40 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ (K : Type) [Field K] [CharZero K]
  (T : Finset K), (⊤ : IntermediateField ℚ K).FG → ∃ (q : ℕ) (u : MvPolynomial ι ℚ) (w : Fin p ⊕ Fin q → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ (∀ a, aeval x (w (.inl a)) = aeval x u * τ a) ∧ (∀ i, AbelianHeightsNs112 τ (aeval x (w i) / aeval x u)) ∧
      {v : Fin p ⊕ Fin q → K | ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y, ConvexMeasureNs1308 x y ∧ aeval y u ≠ 0 ∧ CoreArithmeticNs3170 ψ O y ∧
        ∀ i, aeval y (w i) = aeval y u * v i}.Finite

def polynomial_rings_eq_lem_5700 (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (γ : μ → K) (y : ι → K) (i : ι) : K := aeval (Sum.elim γ y) (a i)

structure MvpolyPolyMvpolyStruct (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) : Prop where
  one : ∃ e : μ → ℚ, ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), polynomial_rings_eq_lem_5700 a (Rat.cast ∘ e) y = y
  dense : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0
  good : ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (y : ι → K), (2 : K)⁻¹ ∈ O → CoreArithmeticNs3170 ψ O y →
    ∀ γ ∈ Γ, CoreArithmeticNs3170 ψ O (polynomial_rings_eq_lem_5700 a (Rat.cast ∘ γ) y)

def IsMvpolyPolyPropPred162 (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) (T : Finset K)
    (S : Set (ι → K)) : Prop := (∀ y ∈ S, (∀ γ ∈ Γ, polynomial_rings_eq_lem_5700 a (Rat.cast ∘ γ) y ∈ S) ∧ ∀ y' ∈ S, ∃ γ, y' = polynomial_rings_eq_lem_5700 a γ y) ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y ∈ S, CoreArithmeticNs3170 ψ O y

end Defs

def PolynomialRingsStruct198 : Prop := ∀ (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
  (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring E, Over ℚ O → IsMatrixLinearPropPred66 ℚ O Set.univ (j ∘ τ) (j ∘ π)) →
    (∀ I, AbelianHeightsNs112 τ (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → IsMatrixLinearPropPred66 ℚ O Set.univ τ π

def IsPolynomialRingsExistsPred386 : Prop := IsMvpolyPolyPropPred170 fun E _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → E) (T₀ T₁ : Finset E), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ) ∧ ∀ c, AbelianHeightsNs112 τ (δ c (z l))) ∧ (∀ g ∈ T₀, AbelianHeightsNs112 τ g) ∧ (∀ I, AbelianHeightsNs112 τ (π I)) ∧
    ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F] (ev : E → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F)
      (a) (Λ : ℝ), (T₀ : Set E) ⊆ B → IsPolynomialRingsExistsPred234 B ev → 1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t)) ≤ Λ ^ m ∧ (CoreArithmeticNs518 B ev T₁ → v M₀ = 1 → (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (mvpoly_poly_eq_lem τ a) * convexMeasureDef_624 (ev ∘ π) t) ≤ 1))

def IsMvpolyPolyEqPred72 : Prop := IsMvpolyPolyPropPred170 fun _ _ _ _ _ _ _ _ x ψ τ _ => IsFinPlaceFinrankMvpolyExistsPred x ψ τ

def IsAbelianHeightsPropPred30 (Q : ∀ (E ι : Type) [Field E] [CharZero E] (s p _m : ℕ) (_ : ι → E) (_ : Fin s → MvPolynomial ι ℚ)
    (_ : Fin p → E) (_ : E), Prop) : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p m : ℕ) (x : ι → E)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) (f : E), adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring E, Over ℚ O → ∃ ρ, Frame ℚ O {z | CoreArithmeticNs3170 ψ O x → O.valuation z = 1} τ ρ ∧
    ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) → Q E ι s p m x ψ τ f

def IsMatrixDetExistsPred66 : Prop := IsAbelianHeightsPropPred30 fun E _ _ _ _ p m x ψ τ f => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (c M₀ : ℕ) (u : Fin c → Fin p → E) (J : Fin c → E) (T₀ T₁ : Finset E),
    0 < M₀ ∧ AbelianHeightsNs112 τ f ∧ (∀ j, J j = (Matrix.of fun a i => δ a (u j i) / u j i).det ∧ J j ≠ 0 ∧
      ∀ i, u j i ∈ adjoin ℚ (Set.range τ)) ∧ (∀ g ∈ T₀, AbelianHeightsNs112 τ g) ∧ ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F]
      (ev : E → F) (v : AbsoluteValue F ℝ), (T₀ : Set E) ⊆ B → IsPolynomialRingsExistsPred234 B ev →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j, ∀ a, v (ev f * ev (mvpoly_poly_eq_lem τ a)) ≤ M₀ * v (ev (J j)) ^ m) ∧ (IsNonarchimedean v →
        (∃ j, ∀ a, v (M₀ * (ev f * ev (mvpoly_poly_eq_lem τ a))) ≤ v (ev (J j)) ^ m) ∧ (CoreArithmeticNs518 B ev T₁ → v M₀ = 1 →
        (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → ∃ (j : _) (ξ : F),
          (v ξ < 1 ∨ ξ = 1 ∧ ∀ i, v (ev (u j i)) = 1) ∧ ∀ a, v (ev f * ev (mvpoly_poly_eq_lem τ a)) ≤ v (ev (J j) * ξ) ^ m))

def IsPolynomialRingsEqPred1536 : Prop := IsAbelianHeightsPropPred30 fun _ _ _ _ _ _ _ x ψ τ _ => IsFinPlaceFinrankMvpolyExistsPred x ψ τ

def LogHeightFinrankSumStruct4 : Prop := ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (τ : Fin p → E) (T : Finset E), (∀ z ∈ T, AbelianHeightsNs112 τ z) →
  ∃ (T' : Finset E) (c : ℝ), T ⊆ T' ∧ (∀ a, τ a ∈ T') ∧ (∀ z ∈ T', AbelianHeightsNs112 τ z) ∧ 0 ≤ c ∧ ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ E) (ev : E → F), (T' : Set E) ⊆ B → IsPolynomialRingsExistsPred234 B ev →
      ∀ z ∈ T', Height.logHeight₁ (ev z) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (ev (τ a)))

def LogHeightDiscrFinrankStruct2 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ∃ (r q : ℕ) (t : Fin q → K),
  IsTranscendenceBasis ℚ t ∧ ∀ (κ : Type) [Finite κ] (C : ℝ), {σ : κ → K | ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ K) (ev : K → F), finrank ℚ F ≤ r → IsPolynomialRingsExistsPred234 B ev → (∀ T, CoreArithmeticNs518 B ev T) → (∀ j, t j ∈ B) → (∀ i, σ i ∈ B) →
      ∀ i, Height.logHeight₁ (ev (σ i)) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ j, Height.logHeight₁ (ev (t j)))}.Finite

def MvpolyPolyMatrixStruct32 : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p : ℕ) (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → IsFinPlaceFinrankMvpolyExistsPred x ψ τ → MvpolyPolyAbsStruct40 x ψ τ

def IsMatrixExistsPred4 {N : ℕ} (g : Matrix (Fin N) (Fin N) ℚ) : Prop := ∃ g', g * g' = 1 ∧
  ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}

def matrixAbsDef_16 (N q : ℕ) : Set (Fin N × Fin N ⊕ Fin q × Fin q → ℚ) :=
  {γ | IsMatrixExistsPred4 (Matrix.of fun i j => γ (.inl (i, j))) ∧ IsMatrixExistsPred4 (Matrix.of fun i j => γ (.inr (i, j)))}

def IsMvpolyPolyEqZeroPred36 : Prop := ∀ (N q : ℕ) (P : MvPolynomial (Fin N × Fin N ⊕ Fin q × Fin q) ℚ),
  (∀ γ ∈ matrixAbsDef_16 N q, eval γ P = 0) → P = 0

def IsMvpolyPolyPropPred198 (Q : ∀ (μ ι K : Type) [Field K] [CharZero K] (s : ℕ) (_ : ι → MvPolynomial (μ ⊕ ι) ℚ)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Set (μ → ℚ)) (_ : Finset K), Prop) : Prop := ∀ (μ ι K : Type) [Fintype ι] [Field K]
  [CharZero K] (s : ℕ) a ψ Γ T, MvpolyPolyMvpolyStruct a ψ Γ → (⊤ : IntermediateField ℚ K).FG → Q μ ι K s a ψ Γ T

def IsMvpolyPolyAbsExistsPred6 : Prop := IsMvpolyPolyPropPred198 fun _ ι K _ _ _ a ψ Γ T => ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (x : ι → E)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → MvpolyPolyAbsStruct40 x ψ τ → ∃ (u₁ u : MvPolynomial ι ℚ)
    (w : Fin p → MvPolynomial ι ℚ), aeval x (u₁ * u) ≠ 0 ∧ (∀ i, aeval x (w i) = aeval x u * τ i) ∧
      {v : Fin p → K | ∃ S, IsMvpolyPolyPropPred162 a ψ Γ T S ∧ (∀ y ∈ S, ConvexMeasureNs1308 x y) ∧ ∃ y ∈ S, aeval y (u₁ * u) ≠ 0 ∧
        ∀ i, v i = aeval y (w i) / aeval y u}.Finite

def IsMvpolyPolyExistsPred130 : Prop := IsMvpolyPolyPropPred198 fun _ ι K _ _ _ a ψ Γ T => ∀ (X : Type) (CoreArithmeticInjNs2 : (ι → K) → Prop) (R : (ι → K) → X → Prop),
  (∀ (E : Type) [Field E] [CharZero E] (x : ι → E), adjoin ℚ (Set.range x) = ⊤ →
    (∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ y, ConvexMeasureNs1308 x y → aeval y u ≠ 0 → ¬ CoreArithmeticInjNs2 y) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      MvpolyPolyAbsStruct40 x ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval x (w i) = aeval x u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset X, ∀ y, ConvexMeasureNs1308 x y → aeval y (u * u₀) ≠ 0 →
          CoreArithmeticInjNs2 y → (∀ i, v i = aeval y (w i) / aeval y u₀) → ∃ z ∈ c, R y z) →
  ∃ c : Finset X, ∀ S, IsMvpolyPolyPropPred162 a ψ Γ T S → (∀ y ∈ S, CoreArithmeticInjNs2 y) → ∃ y ∈ S, ∃ z ∈ c, R y z

end ProjectiveVarieties.D
