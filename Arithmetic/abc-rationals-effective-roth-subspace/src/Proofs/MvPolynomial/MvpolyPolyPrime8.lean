import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace98
import Proofs.NumberField.NumberFieldPlaceMvpoly120

section

noncomputable section
namespace aux_sym_5167.V.AuxNs5038
open aux_sym_4157 MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def aux_sym_6637 {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * aeval e (pderiv i f)

def mvpolyPrimeAevalDef_13 {σ : Type} [Fintype σ] (M : ℕ) (e v : σ → ℚ) (f : MvPolynomial σ ℤ) : Prop := ∀ q : ℕ, q.Prime →
  padicNorm q (aux_sym_6637 e v f) ≤ padicNorm q (aeval e f) * if q ∣ M ∨ padicNorm q (aeval e f) = 1 then 1 else q

def AuxNs324 {σ : Type} [Fintype σ] (g M : ℕ) (e : σ → ℚ) : Prop := ∀ v : σ → ℚ,
  (∀ f, aux_sym_388 g f → g * |aux_sym_6637 e v f| ≤ |aeval e f| ∧ mvpolyPrimeAevalDef_13 M e v f) → v = 0

variable (G : ℕ → ℕ)

def polyComplexCoeffDef_5 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ), n ≤ g → aux_sym_4781.AuxNs2405.aux_decl_161 m π z →
  AuxNs324 (G g) (m * (G g).factorial) fun i : Fin (minpoly ℚ (z 0)).natDegree => (minpoly ℚ (z 0)).coeff i

def AuxNs5706 : Prop := ∀ (n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (L : ℝ) (z : Fin (n + 1) → ℂ), 0 ≤ L →
  aux_sym_4781.AuxNs2405.aux_decl_161 m π z → ‖z‖ ≤ Real.exp L → (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
    ∀ i, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = a ∧ |(a : ℝ)| ≤ Real.exp ((n + 1) * (L + 1))

end aux_sym_5167.V.AuxNs5038
