module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

def aevalSumDef_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def matrixDetAevalDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def numberFieldPolyMatrixDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def numberFieldPolyCoeffDef_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def auxDef_3440 (n : ℕ) : ℕ := (n + 2) ^ 12

def numberFieldPolyCoeffDef_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ auxDef_3440 n ∧ (∀ j, ht (q.coeff j) ≤ auxDef_3440 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ auxDef_3440 n ∧ ∀ j, ht ((c l b).coeff j) ≤ auxDef_3440 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def numberFieldPolyCoeffDef_9 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ auxDef_3440 n ∧ (∀ j, ht (q.coeff j) ≤ auxDef_3440 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ auxDef_3440 n ∧ ∀ j, ht ((c l b).coeff j) ≤ auxDef_3440 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def auxDef_3923 : Prop := aevalSumDef_3 → numberFieldPolyMatrixDef_2 → numberFieldPolyCoeffDef_6

def auxDef_13813 : Prop := matrixDetAevalDef → numberFieldPolyMatrixDef_2 → numberFieldPolyCoeffDef_9

def coeffDef_42 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K),
  ∃ (h_step_25804 : AuxNs143 k K) (e : Fin (h_step_25804.m + 1) ≃ Fin (𝓑.m + 1)), h_step_25804.t = 𝓑.t⁻¹ ∧
    (∀ l, h_step_25804.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, h_step_25804.d l = 𝓑.d (e l)) ∧
    (∀ f, h_step_25804.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, h_step_25804.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (h_step_25804.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def auxDef_11773 : Prop := aevalSumDef_3 → matrixDetAevalDef → numberFieldPolyMatrixDef_2 →
  numberFieldPolyCoeffDef_14 → auxDef_3923 → auxDef_13813 → coeffDef_42 → auxDef_8118

end AuxNs3019.AuxNs6255
