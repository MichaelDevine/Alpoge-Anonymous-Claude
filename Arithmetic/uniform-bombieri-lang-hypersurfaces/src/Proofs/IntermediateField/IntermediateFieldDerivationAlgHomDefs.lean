import Proofs.Galois.GaloisIntermediateFieldNumberField32
import Proofs.Measure.MeasureComplexFilter2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs

noncomputable section

open Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (aux_sym_1914 AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure AuxNs28 (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace AuxNs28
variable (P : AuxNs28 K) {R : Subalgebra k K}

def aux_decl_202 (i : Fin 5) (φ : aux_sym_7939 R) : ℝ := Real.log (aux_sym_1914 (φ.aux_sym_317 (P.w i)))
def ψ : aux_sym_7939 R → ℝ := (P.m : ℝ)⁻¹ • (P.aux_decl_202 0 - P.aux_decl_202 1)
def θ : aux_sym_7939 R → ℝ := P.aux_decl_202 2 - P.aux_decl_202 3

variable (k) in
def derivationSubalgebraFinsetDef (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, AuxNs4911 k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n),
    DerivationStruct U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : AuxStruct14 (aux_sym_7939 R), A.auxDef_70 U P.ψ ∧ A.auxDef_11063 U P.θ) ∧ U.AuxNs324 P.θ ∧
        ∀ ε > (0 : ℝ), U.aux_sym_7037 ((E : ℝ) • P.ψ - P.aux_decl_202 4 + ε • U.α)

end AuxNs28

def intermediateFieldDerivationAlgHomDef_9 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : AuxNs28 K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.derivationSubalgebraFinsetDef k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (auxDef_13294 D u) ^ (j * P.m + e * E + 1)

def System.algHomDef_235 (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.aux_decl_954 x → gen x = ⊤ → Q.AuxNs55 (algebraMap K L ∘ x) →
  (Q.aux_sym_4531 (algebraMap K L ∘ x)).encard ≤ c → ∃ P : AuxNs28 K, P.m ∣ Q.aux_sym_217 c ∧ P.derivationSubalgebraFinsetDef ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.AuxNs1162 (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.aux_sym_8606 (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def auxDef_11920 : Prop := ∀ Q : System, Q.AuxNs263 → Q.algHomDef_235 → Q.AuxNs5246

end aux_sym_5167.aux_sym_7962.Cone
