module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389

namespace AuxNs3590
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ)
  {K : Type} [Field K] [Algebra k K]

def intermediateFieldMvpolyAevalDef (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.auxDef_5983 o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.AuxStruct13 L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

def derivationMvpolyAlgHomDef_4 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ c, algebraMap k K c ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
    ∃ (i : ι') (w : List (Derivation k K K)), (∀ D ∈ w, ∀ a, ω.aux_sym_42 a o ξ D ∈ (algebraMap k K).range) ∧
      1 ≤ O.valuation (w.foldr (fun D f => D f) (aeval (fun l => ξ l / ξ b) (σ i)))

def AuxNs143 (ξ : Fin (r + 1) → K) (s : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical

def intermediateFieldMvpolyAevalDef_6 (K : Type) [Field K] [Algebra k K] (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), ω.auxDef_5983 b x →
    (∀ i, aeval x (σ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K

end AuxNs3590

def numberFieldMvpolyFinrankDef_107 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → ω.AuxNs143 ξ s → ω.derivationMvpolyAlgHomDef_4 o ξ (fun _ : Unit => s) →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
        P.AuxNs346 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ sumDef_48 z (aeval z s) e + A * ω.aux_sym_2182 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_75 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    ω.intermediateFieldMvpolyAevalDef_6 K σ → ω.derivationMvpolyAlgHomDef_4 o ξ σ →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
        P.AuxNs346 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A * ω.aux_sym_2182 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyAevalDef_6 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ξ →
    (∀ b, ω.Λ b = ∅) → ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), AuxNs70 σ →
      (∃ i, aeval ξ (σ i) ≠ 0) → ω.derivationMvpolyAlgHomDef_4 o ξ σ

end AuxNs3019.AuxNs3294
