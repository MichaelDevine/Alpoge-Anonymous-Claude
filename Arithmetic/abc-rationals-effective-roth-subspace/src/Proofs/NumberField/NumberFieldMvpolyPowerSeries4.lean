import Proofs.WittVector.WittMvpolyMatrix61
import Proofs.Galois.GaloisNumberFieldMvpoly13

section

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open MvPolynomial NumberField

def auxDef_12480 {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def matrixDetLogDef {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, auxDef_12480 q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def AuxNs410 {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def mvpolyMatrixLogDef (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, aux_sym_8528.aux_sym_270 X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (aux_sym_9190.AuxNs896.aux_sym_343 ρ) ≠ 0 → (∀ l, x l ≠ 0) → AuxNs410 ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → matrixDetLogDef x V (J / k) → aux_sym_8528.mvpolyDef_267 κ m
        J fun i => x (.inl i)

def auxDef_4408 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def auxDef_12697 : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  mvpolyMatrixLogDef K k (2 ^ 2 ^ L) (2 ^ 2 ^ auxDef_4408 K k L) m ((m + 2) ^ 2 ^ 2 ^ auxDef_4408 K k L)

def mvpolyPowerSeriesMatrixDef_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def aux_sym_471 (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def AuxNs276 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ aux_sym_471 d ∧
  (∀ i, aux_sym_8528.aux_sym_270 2 (aux_sym_471 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    mvpolyPowerSeriesMatrixDef_3 ξ (aux_sym_8528.aux_sym_10132 d x₀) v →
    matrixDetLogDef
        (fun i : {i // aeval (aux_sym_8528.aux_sym_10132 d x₀) (ξ i) ≠ 0} =>
            aeval (aux_sym_8528.aux_sym_10132 d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (aux_sym_8528.aux_sym_10132 d x₀) (pderiv l (ξ i)) * v b l)
      (s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) - aux_sym_471 d)

end aux_sym_4781.aux_sym_9190.AuxNs4048
