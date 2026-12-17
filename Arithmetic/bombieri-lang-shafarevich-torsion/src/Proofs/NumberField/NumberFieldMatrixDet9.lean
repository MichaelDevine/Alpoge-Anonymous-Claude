import Proofs.NumberField.NumberFieldMvpolyMatrixDefs7
import Proofs.Scheme.SchemeGaloisIntermediateField

namespace AuxNs4304

open AuxNs2092.K SchemeGaloisNs AlgebraicGeometry Matrix Height Module

def ringHomDef_20 {K : AuxStruct297} {A : AuxNs4256 K} (P : aux_sym_3628 A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).aux_decl_92 ⁻¹ᵁ O

def numberFieldMatrixDetDef_10 (g N d c : ℕ) : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ aux_sym_3628 A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : aux_sym_3628 A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → RingHomComplexDerivStruct (U := U) t u → aux_sym_4990 Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ aux_sym_5201 Ω a) = aux_sym_3628.map A σ σ.comp_id P → ringHomDef_20 P →
  ∃ (L : AuxStruct297) (_ : NumberField L) (o : AuxNs6058 g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.AuxNs6367 η) ∧ ∀ η, o.AuxNs6367 η → 1 + logHeight (o.y 0) ≤ c * η

def auxDef_4008 : Prop := AuxNs2565.AuxNs3104 →
  ∀ g N d : ℕ, g ≠ 0 → 2 * aux_sym_5756 g ≤ N → 8 ∣ N → ∃ c, numberFieldMatrixDetDef_10 g N d c

end AuxNs4304
