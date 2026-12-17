import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation26
import Proofs.Derivation.DerivationMvpolyPoly39

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

structure AuxNs6477 (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : derivationDef_74 D (y ∘ T)

attribute [instance] AuxNs6477.field AuxNs6477.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def AuxNs193 (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, AuxNs711 O z ∧
  (∀ i, aux_sym_9536 s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def auxDef_12910 (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := auxDef_133 O (Function.update τ l (τ l)⁻¹) l

abbrev aux_decl_369 {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace AuxNs6477
variable {d : ℕ} (X : AuxNs6477 d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def AuxStruct302 (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, aux_sym_9536 s X.τ (e i)
def aux_sym_8606 (O : ValuationSubring X.K) : Prop := AuxNs711 O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (auxDef_13294 X.D u) ^ m
def AuxNs4408 (m : ℕ) (f : X.K) : Prop := ∀ O, mvpolyAlgHomAevalDef_18 X.n O → ∃ u, X.Le O m f u
def AuxNs2025 (m : ℕ) (f : X.K) : Prop :=
  ∀ O, mvpolyAlgHomAevalDef_18 X.n O → ∃ u, (X.aux_sym_8606 O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def auxDef_9850 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * auxDef_13294 X.D u))
def AuxNs1717 (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.AuxNs4408 m (X.y a ^ j * f)) ∧ ∀ O, X.aux_sym_8606 O → X.auxDef_9850 O L m f
def AuxNs6579 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, AuxNs193 s X.τ O ∧ aux_sym_9536 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end AuxNs6477

def mvpolyPrimeAevalDef_11 : Prop := ∀ (d : ℕ) (X : AuxNs6477 d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → AuxNs711 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      mvpolyAlgHomAevalDef_18 X.n O ∧ ∀ u, aeval X.τ q * auxDef_13294 X.D u ∈ O) ∧
  ∀ l, auxDef_12910 X.τ l O → mvpolyAlgHomAevalDef_18 X.n O ∧ ∀ u, auxDef_13294 X.D u ∈ O

def derivationMvpolyAevalDef_7 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → derivationDef_74 D u → AuxNs711 O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def auxDef_7966 : Prop := ∀ (d : ℕ) (X : AuxNs6477 d) (O : ValuationSubring X.K) (π : X.K), mvpolyAlgHomAevalDef_18 X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * auxDef_13294 X.D u) u₀

def AuxNs216 : Prop := ∀ (d L m j : ℕ) (X : AuxNs6477 d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.AuxNs1717 L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.AuxNs2025 (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def mvpolyAevalDef_23 : Prop := ∀ (g d : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  aux_sym_388 (G g) H ∧ ∀ O : ValuationSubring X.K, AuxNs711 O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.aux_sym_8606 O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def auxDef_85 : Prop := ∀ (g d : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  aux_sym_388 (G g) H ∧ ∀ m f, X.AuxNs2025 m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def auxDef_9047 : Prop := ∀ (g d : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.AuxStruct302 (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, auxDef_12910 X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ aux_decl_369 e

def auxDef_5706 : Prop := ∀ (g d m : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.AuxStruct302 (G g) e ∧ ∀ f, X.AuxNs2025 m f → f ∈ aux_decl_369 e

def auxDef_3389 : Prop := ∀ (s d m N : ℕ) (X : AuxNs6477 d) (e : Fin N → X.K), X.AuxStruct302 s X.y → X.AuxStruct302 s e → m ≤ s →
  ∀ f ∈ aux_decl_369 e, X.AuxNs4408 m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.AuxStruct302 (G s) u ∧ X.Le O m f u

def auxDef_7789 : Prop := ∀ (s d N : ℕ) (X : AuxNs6477 d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.AuxStruct302 s X.y → X.AuxStruct302 s w → (∀ i, X.τ i ∈ gen w) → AuxNs711 O w → φ ∉ O → ∃ O', AuxNs193 (G s) X.τ O' ∧ AuxNs711 O' w ∧ φ ∉ O'

def AuxNs200 : Prop := ∀ (s d N : ℕ) (X : AuxNs6477 d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.AuxStruct302 s X.y → X.AuxStruct302 s φ →
  AuxNs193 s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def auxDef_11017 : Prop := ∀ (s d m N : ℕ) (X : AuxNs6477 d) (e : Fin N → X.K) (b : X.K), X.AuxStruct302 s X.y → X.AuxStruct302 s e → m ≤ s →
  ¬ X.AuxNs4408 m b → X.AuxNs6579 (G s) b {f | f ∈ aux_decl_369 e ∧ X.AuxNs4408 m f}

def auxDef_161 : Prop := ∀ (s d m : ℕ) (X : AuxNs6477 d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.AuxStruct302 s X.y →
  m ≤ s → aux_sym_9536 s X.τ b → X.aux_sym_8606 O → X.AuxStruct302 s u → (∀ i, O.valuation (u i) = 1) → auxDef_13294 X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.AuxStruct302 (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (auxDef_13294 X.D u) < O.valuation (auxDef_13294 X.D u')) ∨ X.AuxNs6579 (G s) b {f | X.AuxNs2025 m f}

def auxDef_334 : Prop := ∀ (s d L m : ℕ) (X : AuxNs6477 d) (b : X.K) (O : ValuationSubring X.K), X.AuxStruct302 s X.y → 0 < L →
  L ≤ s → m ≤ s → aux_sym_9536 s X.τ b → X.aux_sym_8606 O → X.auxDef_9850 O L m b ∨ X.AuxNs6579 (G s) b {f | X.AuxNs2025 m f}

def AuxNs57 : Prop := ∀ (s d L m j N : ℕ) (X : AuxNs6477 d) (e : Fin (N + 1) → X.K), X.AuxStruct302 s X.y → X.AuxStruct302 s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.AuxNs1717 L m j (e l)) → ∃ e' : Fin N → X.K, X.AuxStruct302 (G s) e' ∧ (∀ i, e' i ∈ aux_decl_369 e) ∧
    ∀ f ∈ aux_decl_369 e, (∀ a, X.AuxNs2025 m (X.y a ^ j * f)) → f ∈ aux_decl_369 e'

def auxDef_134 : Prop := ∀ (s d L m j N : ℕ) (X : AuxNs6477 d) (e : Fin N → X.K), X.AuxStruct302 s X.y → X.AuxStruct302 s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ aux_decl_369 e, f ≠ 0 → (∀ a, X.AuxNs2025 m (X.y a ^ j * f)) →
    ∃ b ∈ aux_decl_369 e, b ≠ 0 ∧ aux_sym_9536 (G s) X.τ b ∧ X.AuxNs1717 L m j b

def auxDef_10424 : Prop := ∀ (g d : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ aux_sym_9536 (G g) X.τ f ∧ ∀ a, X.AuxNs2025 m (X.y a ^ j * f)

def auxDef_3307 : Prop := AuxNs5920 → derivationDef_108 → AuxNs5256 → mvpolyPrimeAevalDef_11
def auxDef_12010 : Prop := AuxNs5175 → derivationMvpolyAevalDef_7
def auxDef_13951 : Prop := derivationDef_108 → AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → auxDef_7966
def auxDef_11152 : Prop := auxDef_7966 → AuxNs216
def auxDef_14069 : Prop := AuxNs88 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs321 G → mvpolyAevalDef_23 G'
def AuxNs5838 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → mvpolyPrimeAevalDef_11 → ∀ G, mvpolyAevalDef_23 G → auxDef_85 G
def auxDef_9000 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs321 G → auxDef_9047 G'
def auxDef_7576 : Prop := mvpolyPrimeAevalDef_11 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_85 G → auxDef_9047 G → auxDef_5706 G'
def auxDef_3373 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → ∀ G, AuxNs32.AuxNs990 G → auxDef_7789 G
def auxDef_8370 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs200 G'
def auxDef_9724 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → auxDef_3389 G → auxDef_7789 G → auxDef_11017 G'
def AuxNs6029 : Prop := AuxNs5256 → derivationMvpolyAevalDef_7 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1824 G → AuxNs99 G → auxDef_161 G'
def auxDef_1387 : Prop := ∀ G G', AuxNs156 1 G G' → auxDef_161 G → auxDef_334 G'
def AuxNs6565 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs200 G → auxDef_11017 G → auxDef_334 G → AuxNs57 G'
def auxDef_11999 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs57 G → auxDef_134 G'
def auxDef_4132 : Prop := intermediateFieldDerivationAlgHomDef → AuxNs216 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_5706 G → auxDef_134 G → auxDef_10424 G'

end aux_sym_5167.aux_sym_7962.AuxNs2938
