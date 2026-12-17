module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

structure AuxNs100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  aux_sym_3190 : ∀ β, P.aux_sym_10671 (u β) ≠ 0

attribute [instance] AuxNs100.fintype

def aux_sym_226 (P : Pair) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def mvpolyIdealAevalDef_14 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def intermediateFieldMvpolyIdealDef_5 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), mvpolyIdealAevalDef_14 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def AuxNs4911 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace AuxNs100
variable {P : Pair} (𝒰 : AuxNs100 P)

abbrev AuxNs73 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.AuxNs73 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.aux_sym_10671 (𝒰.u β))

def numberFieldDef_210 (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * aux_sym_226 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def numberFieldMvpolyIdealDef_10 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : AuxStruct13 P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * aux_sym_226 P z) →
      mvpolyIdealAevalDef_14 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.numberFieldDef_210 ε ρ z

def mvpolyIdealDef_28 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ),
    intermediateFieldMvpolyIdealDef_5 I h s → 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I h
end AuxNs100

def numberFieldDef_66 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def AuxNs3106 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def numberFieldSumDef_6 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), aux_sym_5267 j u a b ≤ ∑ β, logHeight₁ (j β)

def numberFieldFinrankSumDef_6 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', aux_sym_5267 j u a b ≤ aux_sym_5267 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def intermediateFieldMvpolyFinsetDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : AuxStruct13 K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def intermediateFieldMvpolyAevalDef_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def intermediateFieldDef_19 : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def AuxNs5009 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → AuxNs4911 I e →
    ∃ (X : AuxStruct16) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def intermediateFieldNumberFieldRingHomDef_3 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : AuxStruct16) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : AuxStruct13 P.K F) (z : AuxStruct13 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * aux_sym_226 P z₀) → 𝒰.numberFieldDef_210 ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * aux_sym_226 P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def mvpolyIdealDef_18 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.mvpolyIdealDef_28 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.AuxNs73) ℤ), I.IsPrime → AuxNs4911 I 𝒰.gen → h ∉ I → intermediateFieldMvpolyIdealDef_5 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε I h'

def auxDef_7640 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : AuxNs100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.mvpolyIdealDef_28 𝒟 ε s

def auxDef_13618 : Prop := auxDef_12438 → AuxNs5009

def auxDef_8693 : Prop := numberFieldDef_66 → AuxNs3106 → numberFieldFinrankSumDef_6 → AuxNs432 →
  ∀ 𝒟, AuxNs207 𝒟 → intermediateFieldNumberFieldRingHomDef_3 𝒟

def auxDef_5092 : Prop := intermediateFieldMvpolyFinsetDef_2 → intermediateFieldMvpolyAevalDef_3 → intermediateFieldDef_19 → AuxNs5009 →
  ∀ 𝒟, intermediateFieldNumberFieldRingHomDef_3 𝒟 → mvpolyIdealDef_18 𝒟

def auxDef_3222 : Prop := ∀ 𝒟, mvpolyIdealDef_18 𝒟 → auxDef_7640 𝒟

def auxDef_6667 : Prop := numberFieldDef_66 → AuxNs3106 → numberFieldSumDef_6 →
  ∀ 𝒟, auxDef_7640 𝒟 → numberFieldFinrankFinsetDef_17 𝒟 fun C L => C * (1 + L)

theorem aux_lem_17973 (aux_sym_1762 : numberFieldDef_66) (coordinate : AuxNs3106) (le : numberFieldSumDef_6)
    (compare : numberFieldFinrankSumDef_6) (point : intermediateFieldMvpolyFinsetDef_2) (aux_sym_4310 : intermediateFieldMvpolyAevalDef_3)
    (exchange : intermediateFieldDef_19) (aux_sym_7162 : auxDef_13618) (relation : auxDef_8693)
    (part : auxDef_5092) (all : auxDef_3222) (final : auxDef_6667) : AuxNs4548 :=
  fun dual contraction 𝒟 gate => final aux_sym_1762 coordinate le 𝒟 (all 𝒟
    (part point aux_sym_4310 exchange (aux_sym_7162 dual) 𝒟 (relation aux_sym_1762 coordinate compare contraction 𝒟 gate)))

end aux_sym_5167.V.AuxNs296
