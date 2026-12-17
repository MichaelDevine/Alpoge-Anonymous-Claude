import Proofs.MvPolynomial.MvpolyPolyPrime8
import Proofs.NumberField.NumberFieldMvpolyPoly112

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial Height _root_.aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def mvpolyAevalDef_53 {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := auxDef_4412 (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => aux_sym_6637 y (v a) (ξ i) / aeval y (ξ i)) V

def logDef_88 (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ aux_sym_8528.mvpolyDef_257 X E t

def mvpolyAevalDef_7 {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (aux_sym_3630 : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ aux_sym_3630 v = aux_sym_3630 v' ∧ ∀ i, mvpolyPrimeAevalDef_13 M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |aux_sym_6637 y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |aux_sym_6637 y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def aux_sym_9120 : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → mvpolyFinsetAevalDef_14 T ρ y → H ≠ 0 → H.vars ⊆ T →
      aux_sym_8528.aux_sym_270 X b H →
  aeval y H = 0 → aux_sym_8528.mvpolyDef_257 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, aux_sym_8528.aux_sym_270 X ((b + 1) ^ 2) R ∧ mvpolyFinsetAevalDef_14 (T.erase j) (Function.update ρ j R) y

def AuxNs4598 : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, aux_sym_8528.aux_sym_270 X b (ρ i)) →
  mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y → (∀ i, aux_sym_388 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, aux_sym_8528.aux_sym_270 X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (aux_sym_9190.AuxNs896.aux_sym_343 ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          aux_sym_9190.AuxNs4048.AuxNs410 ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = aux_sym_6637 y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, aux_sym_388 (c + 2) P ∧ x l = aeval y P

def matrixDef_355 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ auxDef_4412 f (fun i a => V a i / f i) W) →
      aux_sym_9190.AuxNs4048.matrixDetLogDef f V (W - s ^ 2)

def AuxNs4646 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), aux_sym_388 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def auxDef_6723 (A L : ℕ) : ℕ := aux_sym_9190.AuxNs4048.auxDef_4408 (2 ^ (4 * A + 4)) 1 (L + 2)

def mvpolyLinIndepLogDef : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, aux_sym_8528.aux_sym_270 X (2 ^ 2 ^ L) (ρ i)) → mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y →
      (∀ i, aux_sym_388 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ auxDef_6723 A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ mvpolyAevalDef_53 ξ y v (2 * J)) ∨
        aux_sym_8528.mvpolyDef_267 (2 ^ 2 ^ auxDef_6723 A L) m J (y ∘ e)

def aux_sym_9341 (A : ℕ) : ℕ := aux_sym_8097 3 (100 * (A + 1) ^ 2)

def auxDef_6399 : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, aux_sym_388 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ aux_sym_9341 A : ℕ) ≤ J →
    logDef_88 m (aux_sym_9341 A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ mvpolyAevalDef_53 ξ y v (2 * J)

def mvpolyExpCardDef : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (aux_sym_3630 : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, aux_sym_388 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ aux_sym_9341 (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        logDef_88 m (aux_sym_9341 (3 * A + 2)) J (y ∘ t) ∨ mvpolyAevalDef_7 ξ y M ((A + 1) * ρ) aux_sym_3630

def AuxNs3483 : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ logDef_88 (4 * a * (E + 2) ^ (k + 1)) E J t

def AuxNs4308 : Prop := AuxNs2616.AuxNs370.placeIdealDef_3 → matrixDef_355
def AuxNs4440 : Prop := AuxNs4598 → matrixDef_355 → aux_sym_9190.AuxNs4048.matrixDef_47 → AuxNs4646
    → aux_sym_9190.AuxNs4048.auxDef_12697 → mvpolyLinIndepLogDef
def AuxNs5931 : Prop := aux_sym_9120 → mvpolyLinIndepLogDef → auxDef_6399
def AuxNs5428 : Prop := AuxNs3435 → expDef_15 → auxDef_6399 → mvpolyExpCardDef

end aux_sym_4781.aux_sym_2335.AuxStruct14
