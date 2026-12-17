import Proofs.NumberField.NumberFieldMvpolyMatrix58
import Proofs.Scheme.SchemeSheafIntermediateField

noncomputable section

open MvPolynomial aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_4033.AuxNs305

def mvpolyAlgHomComplexDef_13 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → mvpolyDef_82 F →
  (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → AuxNs376.OffBoundary2 g e x O →
    ∃ (F' : MvPolynomial (Fin n) K) (h : GL (Fin n) (AlgebraicClosure K)),
      (∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F' ∧ mvpolyDef_82 F₀) ∧
        map (algebraMap K (AlgebraicClosure K)) F' = subst h.val (map (algebraMap K (AlgebraicClosure K)) F)) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => AuxNs5216.aux_decl_196 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → AuxNs376.IsLogOnInternal g e x O (AuxNs5216.aux_decl_196 k m τ (f i))

end aux_sym_4033.AuxNs305
