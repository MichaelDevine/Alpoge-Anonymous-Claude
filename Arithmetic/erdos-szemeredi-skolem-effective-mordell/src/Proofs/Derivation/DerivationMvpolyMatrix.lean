module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.AuxNs1934.aux_sym_66 aux_sym_5167.V.AuxNs289
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (AuxNs1230)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196 derivationSumDef_11 auxDef_14247 AuxNs192)
open Fintype (card)
variable (G : ℕ → ℕ)

def derivationSubmoduleDef_4 : Prop := ∀ (X : AuxStruct121) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.AuxNs1374 g (G e) J → X.derivationSubmoduleDef_10 g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.AuxNs670 (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.AuxNs2493 e Φ → X.derivationMatrixDetDef_15 E Φ v Λ → X.derivationMatrixDetDef_15 E Φ v' Λ

def derivationMatrixDetDef_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), derivationSumDef_11 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => aux_sym_133 (v ∘ a b) (x l)).det ≠ 0

def derivationDef_59 : Prop := ∀ (X : AuxStruct121) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.AuxNs32 g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, aux_sym_9536 g X.y (u a (X.T i))) → aux_sym_9536 g X.y x →
    aux_sym_9536 (G g) X.y (aux_sym_133 u x)

def derivationDef_82 : Prop := ∀ (X : AuxStruct121) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.AuxNs32 g →
  X.AuxNs670 g v → k ≤ g → X.derivationDef_68 (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, derivationSumDef_11 v (aux_decl_196 (k := k) (X.T ∘ i))

def derivationMvpolyAevalDef_9 : Prop := ∀ (X : AuxStruct121) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.AuxNs32 g → X.AuxNs670 g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, aux_sym_9536 (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ aux_sym_388 (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b)

def sumDef_136 : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : AuxStruct121) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs670 g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, aux_sym_5179 w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b)) = 0

def auxDef_6386 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ → X.AuxNs670 g v →
    X.derivationMatrixDetDef_15 E Φ v Λ → X.aux_sym_10069 E Φ v ≤ r * Λ + G r

def derivationMatrixFinsetDef : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ → X.AuxNs670 g v → AuxNs1384 g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.AuxNs2493 (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, aux_sym_5179 w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        aux_sym_5179 w (X.z.val (aux_sym_133 (fun j => ∑ b, c (a j) b • v b) x)) * X.finsetOptionDef_6 E Φ v w ^ 2 ^ m ≤
          X.finsetOptionDef_6 E Φ' v w ^ 2 ^ m

def derivationSumProdDef : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : AuxStruct13 K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, aux_sym_133 (v ∘ a) h ∈ z.A ∧ (∀ j b, aux_sym_133 (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, aux_sym_133 (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (aux_sym_133 (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (aux_sym_133 (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (aux_sym_133 (v ∘ a) (x l))

def auxDef_9910 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.AuxNs1374 g (G g) J →
  X.AuxNs2493 g Φ → X.AuxNs670 g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.derivationMatrixDetDef_15 E Φ v (-Λ) →
  (∀ w b, aux_sym_5179 w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (aux_sym_133 (v ∘ a) (aux_decl_196 (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.AuxNs2493 (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.aux_sym_10069 E Φ' v - X.aux_sym_10069 E Φ v) + G g

def AuxNs5256 : Prop := ∀ (X : AuxStruct121) (g : ℕ), X.AuxNs32 g →
  (∀ ξ : Fin X.s → X.K, (∀ i, aux_sym_9536 g X.y (ξ i)) → aux_sym_7846 X.D ξ ≠ 0 → ∃ D, intermediateFieldDerivationDef_17 X.κ D ξ ∧ X.AuxNs670 (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, aux_sym_9536 g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, AuxNs5957.AuxNs1177 X.κ D t ∧ X.AuxNs670 (G g) D

def derivationDef_134 : Prop := ∀ (X : AuxStruct121) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.AuxNs32 g → b + r = X.s → AuxNs5957.AuxNs1177 X.κ D t → X.AuxNs670 g D → X.AuxNs670 g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ aux_sym_9536 (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), intermediateFieldDerivationDef_17 X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ intermediateFieldDef_48 X.κ t) →
        (aux_sym_7846 D τ * aux_sym_7846 v (ξ ∘ B')) ^ 2 = (Δ * aux_sym_7846 X.D ξ * aux_sym_7846 (D' ∘ B) τ) ^ 2

open Classical in
def logDef_105 (X : AuxStruct121) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (aux_sym_5179 w (X.z.val (aux_sym_7846 D τ))) -
    w.elim 0 fun q => if ∃ k, aux_sym_5179 w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def derivationOptionSumDef : Prop := ∀ (X : AuxStruct121) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.aux_decl_607 G g J → AlgebraicIndependent X.κ t → (∀ k, aux_sym_9536 g X.y (t k)) →
  AuxNs5957.AuxNs1177 X.κ D t → (∀ w, aux_sym_7846 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ intermediateFieldDef_48 X.κ t ∧ aux_sym_9536 g X.y (τ w k)) →
    (Function.support fun w => logDef_105 X D (τ w) w).Finite ∧ ∑ᶠ w, logDef_105 X D (τ w) w ≤ J / (g + 1)

def derivationLogFinsetDef : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.AuxNs1374 g (G g) J → X.AuxNs2493 g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, aux_sym_9536 g X.y (t k)) → AuxNs5957.AuxNs1177 X.κ D t → X.AuxNs670 g D →
  X.AuxNs670 g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, aux_sym_7846 D τ ≠ 0 ∧
    (∀ k, τ k ∈ intermediateFieldDef_48 X.κ t ∧ aux_sym_9536 (G g) X.y (τ k)) ∧
      Real.log (X.finsetOptionDef_6 E Φ X.D w) + Real.log (aux_sym_5179 w Δ) ≤ Real.log (X.finsetOptionDef_6 E Φ v w) + logDef_105 X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def auxDef_2877 : Prop := intermediateFieldDerivationSumDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → derivationDef_119 G →
  derivationSubmoduleDef_4 G'
def auxDef_9740 : Prop := AuxNs192 → derivationMatrixDetDef_12
def auxDef_8086 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G → derivationDef_59 G'
def auxDef_12782 : Prop := intermediateFieldDerivationSumDef_2 → derivationMatrixDetDef_12 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  derivationDef_59 G → derivationDef_82 G'
def auxDef_1772 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → derivationDef_119 G → derivationMvpolyAevalDef_9 G'
def auxDef_4901 : Prop := ∀ G G', Lift G G' → AuxNs1781 G → derivationDef_119 G → derivationMvpolyAevalDef_9 G → sumDef_136 G'
def auxDef_7994 : Prop := AuxNs1230 → AuxNs4503 → ∀ G G', Lift G G' → derivationSubmoduleLogDef G → auxDef_6386 G'
def auxDef_12645 : Prop := AuxNs1230 → finsetDef_199 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → derivationDef_119 G →
  derivationSubmoduleLogDef G → derivationDef_59 G → derivationMatrixFinsetDef G'
def auxDef_5304 : Prop := AuxNs1230 → derivationSumProdDef → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → derivationDef_119 G →
  derivationSubmoduleLogDef G → derivationDef_59 G → derivationMatrixFinsetDef G → auxDef_9910 G'
def auxDef_10507 : Prop := derivationMatrixDetDef_12 → ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → derivationSubmoduleLogDef G →
  derivationDef_59 G → derivationSubmoduleDef_4 G → derivationDef_82 G → sumDef_136 G → auxDef_6386 G → auxDef_9910 G →
  auxDef_3850 G'
def auxDef_3350 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → intermediateFieldDerivationSumDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs5256 G'
def auxDef_3218 : Prop := intermediateFieldDerivationSumDef_2 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → derivationDef_134 G'
def auxDef_8182 : Prop := auxDef_9063 → auxDef_12438 → intermediateFieldDerivationRingHomDef_3 → placeIdealDef_3 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  AuxNs1781 G → AuxNs228.auxDef_3752 G → AuxNs47.sumDef_64 G → numberFieldFinrankFinsetDef_12 G → derivationOptionSumDef G'
def auxDef_13023 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → derivationDef_119 G → derivationSubmoduleLogDef G →
  AuxNs5256 G → derivationDef_134 G → AuxNs228.AuxNs1101 G → derivationLogFinsetDef G'
def AuxNs3379 : Prop := auxDef_9063 → AuxNs1230 → ∀ G G', Lift G G' → AuxNs1781 G → derivationSubmoduleLogDef G → AuxNs5256 G →
  derivationOptionSumDef G → derivationLogFinsetDef G → AuxNs3730 G'

end aux_sym_5167.V.AuxNs1934.AuxNs5464
