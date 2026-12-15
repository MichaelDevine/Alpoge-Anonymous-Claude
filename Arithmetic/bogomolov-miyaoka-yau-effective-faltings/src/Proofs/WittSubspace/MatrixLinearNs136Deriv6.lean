import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm
open Fintype (card)

section

variable {ι F : Type} [Fintype ι] [Field F]

def derivDef_6 (x u : ι → F) (p : MvPolynomial ι ℤ) : F := ∑ l, u l * aeval x (pderiv l p)

def IsMatrixDerivSumEqZeroPred (g : ℕ) (x u : ι → F) : Prop := ∀ p, Bounded2 g p → aeval x p = 0 → derivDef_6 x u p = 0

def IsMvpolyPolySumExistsPred (g e : ℕ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ n ≤ g, ∀ T : Fin n → ι, Exceptional e (x ∘ T) ∨ LinearIndependent F fun t a => u a (T t)

def IsMvpolyPolyPropPred22 {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l'

def IsInfPlaceFinPlaceLogHeightMemPred {κ : Type} (w : AbsoluteValue F ℝ) (y v : ι → F) (b : ι) (p : κ → MvPolynomial ι ℤ) (e : κ → ℕ) : ℝ :=
  max (⨆ a, w ((v a * y b - y a * v b) / y b ^ 2)) (⨆ j, w (derivDef_6 y v (p j) / aeval y (p j) - e j * v b / y b))

def CoreArithmeticNs2582 (w : AbsoluteValue F ℝ) (x t : ι → F) : Prop := ∀ l, w (t l / x l) ≤ 1

def IsWittSubspacePropPred40 (k : ℕ) {N : ℕ} {V : Type} [AddCommGroup V] [Module F V] (Ψ : MultilinearMap F (fun _ : Fin N => V) F) :
    Prop := ∀ (t : Fin N → V) (S : Finset (Fin N)) (t₀ : V), k < S.card → (∀ i ∈ S, t i = t₀) → Ψ t = 0

variable [NumberField F]

def LinearRecurrenceNs (w : FinitePlace F) (x t : ι → F) : Prop :=
  ∀ l, w (t l / x l) ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ (w (x l) = 1 → w (t l / x l) ≤ 1)

def ConvexMeasurePermNs (Λ : ℝ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  (∀ (v : InfinitePlace F) a l, v (u a l / x l) ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ,
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace F, w ((q : ℕ) : F) < 1 → ∀ l, ∃ c : F, w c ≤ 1 ∧
      (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

def IsWittSubspaceExistsPred8 (g e : ℕ) (Λ : ℝ) (x : ι → F) : Prop := ∃ s ≤ e, ∃ u : Fin s → ι → F,
  (∀ a, IsMatrixDerivSumEqZeroPred g x (u a)) ∧ IsMvpolyPolySumExistsPred g e x u ∧ IsMvpolyPolyPropPred22 x u ∧ ConvexMeasurePermNs Λ x u

end

variable (G : ℕ → ℕ)

def IsFinrankSumNeZeroPred : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → IsWittSubspaceExistsPred8 g (G g) ((∑ l, ht (x l)) / (g + 1)) x

def IsLogHeightDiscrFinrankExistsPred16 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → ∃ v : ι → F, IsMatrixDerivSumEqZeroPred g x v ∧ (∀ l, v l ≠ 0 ∨ ht (x l) ≤ G g) ∧
    ∀ a b, infPlaceFinPlaceDef_4 (fun l => v l / x l) (fun l (_ : Unit) => x l) a b ≤
      Real.log |(discr F : ℝ)| + (∑ l, logHeight₁ (x l)) / (g + 1) + G g

def IsMvpolyPolyFinrankExistsPred80 : Prop := ∀ (g : ℕ) (ι κ μ ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (p : κ → μ → MvPolynomial ι ℤ) (e : κ → ℕ) (f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ) (n : ν → ℕ),
  card ι + card κ + card μ + card ν ≤ g → (∀ j k, (p j k).IsHomogeneous (e j) ∧ Bounded2 g (p j k)) →
  (∀ i, (f i).1.IsHomogeneous (n i) ∧ (f i).2.IsHomogeneous (n i) ∧ Bounded2 g (f i).1 ∧ Bounded2 g (f i).2) →
  ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), finrank ℚ F ≤ g → y ≠ 0 → (∀ j, ∃ k, aeval y (p j k) ≠ 0) →
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded2 g r → aeval y r = 0 → derivDef_6 y v r = 0) ∧
      ((∃ a b, v a * y b ≠ y a * v b) ∨ logHeight y ≤ G g) ∧
      (∀ i, aeval y (f i).2 ≠ 0 → derivDef_6 y v (f i).1 * aeval y (f i).2 ≠ aeval y (f i).1 * derivDef_6 y v (f i).2 ∨
        ht (aeval y (f i).1 / aeval y (f i).2) ≤ G g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (y a) ≤ w (y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval y (p j k')) ≤ w (aeval y (p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (IsInfPlaceFinPlaceLogHeightMemPred w y v (b w) (fun j => p j (k w j)) e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval y (p j k)) < w (y a) ^ e j), WittSubspaceNs1084.logNorm w) +
              Real.log |(discr F : ℝ)| + logHeight y / (g + 1) + G g

def IsMvpolyPolyInfPlaceNeZeroPred : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 ρ x v → (∀ l, x l ≠ 0) → Exceptional (G g) (x ∘ .inl) ∨
      ∀ (N k : ℕ) (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (A : InfinitePlace F → ℝ) (B : FinitePlace F → ℝ),
        Ψ ≠ 0 → IsWittSubspacePropPred40 k Ψ → (Function.support B).Finite →
        (∀ (w : InfinitePlace F) t, (∀ i, CoreArithmeticNs2582 w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-A w)) →
        (∀ (w : FinitePlace F) t t₀, LinearRecurrenceNs w x (t₀ ᵥ* Matrix.of v) →
          (∀ i, t i = t₀ ∨ CoreArithmeticNs2582 w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-B w)) →
        ∑ w : InfinitePlace F, w.mult * A w + ∑ᶠ w, B w ≤
          k * Real.log |(discr F : ℝ)| + N * ((∑ l, logHeight₁ (x l)) / (g + 1) + finrank ℚ F)

def const : ℕ → ℕ := jump^[4] MatrixLinearNs768.coreArithmeticDef_2614

def ExplicitInequalities : Prop :=
  Computable const ∧ IsFinrankSumNeZeroPred const ∧ IsLogHeightDiscrFinrankExistsPred16 const ∧ IsMvpolyPolyFinrankExistsPred80 const ∧ IsMvpolyPolyInfPlaceNeZeroPred const

end Arithmetic2.MatrixLinearNs136
