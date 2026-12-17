module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation35
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

def AuxNs3590.AuxNs4382.mvpolyFinsetDef_13 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.AuxStruct13 E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.AuxStruct13 L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.AuxNs346 b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g (fun t : T => b t) (b l)) ∧
    ∀ p : G.AuxStruct13 E, p ∈ H ↔ δ.AuxNs3351 E p

def AuxNs3590.AuxNs4382.mvpolyOptionAevalDef_20 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWithInternal (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ → ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
    ω.aux_sym_223 → AuxNs4373 g θ ρ ω → G.mvpolyOptionAevalDef_20 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.intermediateFieldMvpolyAevalDef o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, AuxNs70 σ → (∀ i, AuxNs302 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.AuxStruct13 E),
      P.AuxNs346 (fun l => algebraMap F E (z l)) → P.aux_sym_7508 σ →
      ∃ (H : AddSubgroup (G.AuxStruct13 E)) (Q : G.AuxStruct13 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.mvpolyFinsetDef_13 (A g) H ∧ Q.AuxNs346 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).aux_sym_7508 σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.aux_sym_2182 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs2747 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : AuxNs3590 ρ)
    (G : ω.AuxNs4382) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.AuxStruct13 E) | G.mvpolyFinsetDef_13 g H}.Finite

end AuxNs3019.AuxNs3294
