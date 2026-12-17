module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

def finsetCardDef_77 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, aux_sym_9536 g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def mvpolyLinIndepCoeffDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def AuxNs1824 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.AuxStruct302 g y' → aux_sym_9536 g E.y x → aux_sym_9536 (G g) y' x

def auxDef_6669 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.AuxStruct302 g w → E.AuxStruct302 g e → Fintype.card μ ≤ g →
  (∀ m, aux_sym_9536 g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), aux_sym_388 (G g) Q ∧ (∀ m k, aux_sym_388 (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def AuxNs2262 : Prop := ∀ G, auxDef_230 G → AuxNs1824 fun g => G (g + 1)

def auxDef_9272 : Prop := auxDef_9374 → AuxNs3435 → ∀ G, aux_sym_8606 G → intermediateFieldSubmoduleSumDef G → Quot G → auxDef_6669 G^[4]

def auxDef_1388 : Prop := auxDef_9374 → AuxNs3435 → finsetCardDef_77 → mvpolyLinIndepCoeffDef_2 → ∀ G, aux_sym_8606 G →
  AuxNs1824 (fun g => G (g + 1)) → auxDef_6669 G^[4] → aux_sym_309 G → AuxNs1834 G → Span G^[10]

def auxDef_13397 : Prop := auxDef_9374 → AuxNs3435 → finsetCardDef_77 → mvpolyLinIndepCoeffDef_2 → AuxNs2262 →
  auxDef_9272 → auxDef_1388 → auxDef_8127

end aux_sym_5167.V.aux_sym_7037.AuxNs32
