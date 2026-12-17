import Proofs.Galois.GaloisIntermediateFieldNumberField32
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

structure AuxNs465 {n : ℕ} (X : aux_sym_6047 n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] AuxNs465.field AuxNs465.charZero AuxNs465.algebra

def AuxNs4021 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.auxDef_33 (Q : System) {n : ℕ} (X : aux_sym_6047 n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.aux_decl_954 x ∧ Q.AuxNs55 x ∧
  (Q.aux_sym_4531 x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.aux_decl_194 (Q : System) {n : ℕ} {X : aux_sym_6047 n} (R : AuxNs465 X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.aux_sym_226 R.u (algebraMap X.K R.Ω ∘ x)

def auxDef_12473 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n), Nonempty (AuxNs465 X)

def AuxNs4333 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ AuxNs4021 K O' w

def AuxNs6724 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n) (O : ValuationSubring X.K), mvpolyAlgHomAevalDef_18 n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def derivationDef_104 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n) (O : ValuationSubring X.K), mvpolyAlgHomAevalDef_18 n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), auxDef_13294 E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), auxDef_13294 E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def auxDef_4412 : Prop := ∀ (n : ℕ) (X Y : aux_sym_6047 n) (ι : Y.K →+* X.K) (R : AuxNs465 X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → AuxNs4021 X.K O (R.u * algebraMap X.K R.Ω a) →
  mvpolyAlgHomAevalDef_18 n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (auxDef_13294 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (auxDef_13294 Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (auxDef_13294 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (auxDef_13294 Y.D u'))))

def algHomDef_145 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n) (R : AuxNs465 X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → auxDef_13294 R.D ξ ∈ O

def aux_decl_304 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def auxDef_1866 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.AuxNs263 → Q.aux_decl_954 x → μ ≠ 0 → Q.aux_decl_954 (Q.aux_sym_226 μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.aux_sym_226 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.AuxNs55 x → Q.AuxNs55 (Q.aux_sym_226 μ (ρ ∘ x)) ∧
      Q.aux_sym_4531 (Q.aux_sym_226 μ (ρ ∘ x)) = (fun z => (z.1, Q.aux_sym_226 μ (ρ ∘ z.2))) '' Q.aux_sym_4531 x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.AuxNs1162 x (O.comap ρ) a → Q.AuxNs1162 (Q.aux_sym_226 μ (ρ ∘ x)) O (μ * ρ a))

def auxDef_10654 : Prop := ∀ (Q : System) (n c j k : ℕ) (X : aux_sym_6047 n) (R : AuxNs465 X) (x : Fin Q.N → X.K), Q.AuxNs263 → Q.AuxNs5246 →
  Q.auxDef_33 X c x → ∃ f ∈ gen (Q.aux_decl_194 R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.aux_decl_194 R x)) ∧ (Q.aux_sym_8606 (Q.aux_decl_194 R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.AuxNs1162 (Q.aux_decl_194 R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.aux_decl_194 R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.aux_sym_217 c) * (Q.pow (Q.aux_decl_194 R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (auxDef_13294 R.D ξ) ^ (j * Q.aux_sym_217 c + k * Q.E + 1)

def System.ringHomAevalDef_2 (Q : System) {n : ℕ} {X Y : aux_sym_6047 n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.aux_sym_4531 x ∧ ι ∘ x' = Q.aux_sym_226 a⁻¹ x ∧ ι ∘ z' = Q.aux_sym_226 a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def ringHomAevalDef_3 : Prop := ∀ (Q : System) (n c j : ℕ) (X : aux_sym_6047 n) (x : Fin Q.N → X.K), Q.AuxNs263 → Q.AuxNs5246 → Q.auxDef_33 X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.aux_sym_226 a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), mvpolyAlgHomAevalDef_18 n O → Q.AuxNs1162 x O a → ∃ u, X.Le O ((j * Q.aux_sym_217 c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.aux_sym_217 c + i) * Q.W) * F) u) ∧
    ∀ (Y : aux_sym_6047 n) (ι : Y.K →+* X.K) a z l x' z' b, Q.ringHomAevalDef_2 ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.aux_sym_217 c + i) * Q.W) * F →
        Y.auxDef_6705 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.aux_sym_217 c + (n + 5) * Q.E + 1) * Q.W) b

def auxDef_5082 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → auxDef_12473
def auxDef_2623 : Prop := derivationDef_108 → AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs6724 → derivationDef_104
def auxDef_9602 : Prop := intermediateFieldRingHomComapDef_2 → derivationDef_104 → auxDef_4412
def auxDef_2484 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → auxDef_1866 → auxDef_10654
def auxDef_5725 : Prop := intermediateFieldRingHomComapDef_2 → auxDef_12473 → AuxNs4333 → auxDef_4412 → algHomDef_145 → aux_decl_304 → auxDef_1866 → auxDef_10654 →
  ringHomAevalDef_3

end aux_sym_5167.aux_sym_7962.Cone
