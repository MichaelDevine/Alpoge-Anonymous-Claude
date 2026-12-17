import Proofs.IntermediateField.IntermediateFieldValuationRingHom2
import Proofs.General.DetTraceExpDefs
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom12

noncomputable section

namespace aux_sym_5167.AuxNs727

open AuxNs6291 AuxNs4657 IntermediateField
open scoped NNReal

def aux_sym_371 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ aux_sym_2928 Ω F → derivationDef_81 X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ (b : aux_sym_3292 L t) (p : ℝ), valuationNnrealSumDef_2 L X b.1 p →
      aux_decl_511 b.1 P N c ≤ w * (aux_sym_6360 (aux_sym_10069 Ω (aux_sym_5384 X 2 b.1) e) - p)) ∧
    auxDef_1259 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : AuxNs409 L F' t, C.X = X' → ε * C.aux_sym_5702 ≤ ht L t i P - ht L t i N

def aux_sym_6058 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F), 2 ≤ aux_sym_2928 Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    auxDef_1259 X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : AuxNs409 L F' t, C.X = X' → ht L t i χ ≤ c * C.aux_sym_5702

def AuxNs279 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [AuxNs699 Ω F],
  2 ≤ aux_sym_2928 Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (intermediateFieldRingHomAlgHomDef_9 k Ω F) Ω) F₀)
    (_ : AuxNs699 (algebraicClosure (intermediateFieldRingHomAlgHomDef_9 k Ω F) Ω) F₀) (j : F₀ →+* F),
      AuxNs5990 (algebraMap (algebraicClosure (intermediateFieldRingHomAlgHomDef_9 k Ω F) Ω) Ω) j

structure AuxNs1802 (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * aux_sym_2928 Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, aux_sym_57 F σ
  aux_sym_2534 : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def derivationDef_101 (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [AuxNs699 Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [AuxNs699 Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), AuxNs1802 k Ω F x δ → 10 ^ 20 ≤ aux_sym_2928 Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure MvpolyAlgHomAevalStruct (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def aux_sym_4731 (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def submoduleLinIndepAlgHomDef : Prop := derivationDef_101 fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), derivationDef_81 X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), MvpolyAlgHomAevalStruct k O z →
      ∃ (t : K) (L : Subfield Ω) (b : aux_sym_3292 L (algebraMap K Ω t)), t ∈ O ∧ AuxNs311 L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ aux_sym_4731 δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : aux_sym_3292 L (algebraMap K Ω t), b.AuxNs3684 σ b' ∧ valuationNnrealSumDef_2 L X b'.1
          (aux_sym_6360 (aux_sym_10069 Ω (aux_sym_5384 X 2 b'.1) e) - aux_sym_6360 (b'.1 (J / algebraMap K Ω (aux_sym_4731 δ t z))))

def AuxNs96 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F),
  3 ≤ aux_sym_2928 Ω F → derivationDef_81 X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), AuxNs311 L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : AuxNs699 Ω' F') (C : AuxNs409 L F' t)
      (j : F →+* F'), AuxNs5990 i j ∧ C.X.x = j X.x

def AuxNs315 : Prop := derivationDef_101 fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), MvpolyAlgHomAevalStruct k O z →
    ∃ t ∈ O, aux_sym_4731 δ t z ≠ 0 ∧ f / aux_sym_4731 δ t z ^ n ∈ O ∧ ∀ i, x i * (f / aux_sym_4731 δ t z ^ n) ∈ O

def auxDef_9140 : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [AuxNs699 Ω F] (r : ℕ),
  r + 4 = 3 * aux_sym_2928 Ω F → Algebra.trdeg k (intermediateFieldRingHomAlgHomDef_9 k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (intermediateFieldRingHomAlgHomDef_9 k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : AuxNs699 Ω₀ F₀) (x : Fin (r + 1) → intermediateFieldRingHomAlgHomDef_9 k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        AuxNs1802 k Ω₀ F₀ x δ

end aux_sym_5167.AuxNs727
