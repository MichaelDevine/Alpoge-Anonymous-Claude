import Proofs.Galois.GaloisIntermediateFieldNumberField19
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

noncomputable section

open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  aux_sym_8326 : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  aux_sym_3958 : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def AuxNs32 (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, aux_sym_388 s (Q.eqn i) ∧ ∀ S, aux_sym_388 s (Q.aux_sym_3958 S i) ∧ aux_sym_388 s (Q.δ S i)

def aux_sym_226 (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def aux_decl_954 (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def AuxNs6072 (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.aux_sym_3958 S i) = 0

def aux_sym_4531 (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.AuxNs6072 x z.1 (Sum.elim z.2 b)}

def AuxNs55 (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.aux_sym_4531 (ρ ∘ x),
  ∃ z' ∈ Q.aux_sym_4531 x, z = (z'.1, ρ ∘ z'.2)

def aux_sym_8606 (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.aux_sym_4531 x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def AuxNs1162 (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.aux_sym_4531 x, ∃ p ∈ Q.aux_sym_8326, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def AuxNs4698 (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.aux_sym_4531 x, ∀ p ∈ Q.aux_sym_8326, v (z.2 p) ≤ v (a ^ Q.wt p)

structure AuxNs263 : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.aux_sym_8326, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.aux_decl_954 x → (Q.base, x) ∈ Q.aux_sym_4531 x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.aux_sym_4531 x, ∃ p ∈ Q.aux_sym_8326, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.aux_decl_954 (Q.aux_sym_226 μ x) ∧ ∀ z ∈ Q.aux_sym_4531 x, (z.1, Q.aux_sym_226 μ z.2) ∈ Q.aux_sym_4531 (Q.aux_sym_226 μ x)
  aux_sym_2534 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.aux_decl_954 x → Q.AuxNs6072 x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.aux_sym_3958 S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.aux_decl_954 x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.aux_sym_4531 x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.aux_sym_8326, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.aux_sym_226 η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.aux_decl_954 x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.aux_sym_8606 x O → Q.AuxNs1162 x O 1

def aux_sym_217 (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def AuxNs5246 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.aux_decl_954 x → gen x = ⊤ → Q.AuxNs55 (algebraMap K L ∘ x) →
  (Q.aux_sym_4531 (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.aux_sym_8606 (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.AuxNs1162 (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.aux_sym_217 c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (auxDef_13294 D u)) ^ (j * Q.aux_sym_217 c + k * Q.E + 1)

def aux_decl_507 {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.AuxNs55 (algebraMap F E ∘ x) →
    ∀ v ∉ aux_sym_279.aux_sym_325 E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.aux_sym_4531 (algebraMap F E ∘ Q.aux_sym_226 μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def finrankDef_64 (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.aux_decl_954 x → S.Finite → Q.aux_decl_507 x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.AuxNs4698 (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.AuxNs4698 (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (primeSum_2 S + Real.log |(discr F : ℝ)|) + B)

end System

def auxDef_14184 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.AuxNs32 g → Q.AuxNs263 → Q.AuxNs5246 → Q.finrankDef_64 g (1 / (g + 1)) (G g)

end aux_sym_5167.aux_sym_7962.Cone
