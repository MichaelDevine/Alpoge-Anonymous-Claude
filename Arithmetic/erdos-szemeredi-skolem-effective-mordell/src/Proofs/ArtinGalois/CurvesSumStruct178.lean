module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

def SumStruct178 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def MatrixDetSumStruct20 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def MatrixDetCoeffStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def CoeffNatDegStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def artinGaloisDef_424 (n : ℕ) : ℕ := (n + 2) ^ 12

def CoeffNatDegSumStruct2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ artinGaloisDef_424 n ∧ (∀ j, ht (q.coeff j) ≤ artinGaloisDef_424 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ artinGaloisDef_424 n ∧ ∀ j, ht ((c l b).coeff j) ≤ artinGaloisDef_424 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def CoeffNatDegSumStruct6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ artinGaloisDef_424 n ∧ (∀ j, ht (q.coeff j) ≤ artinGaloisDef_424 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ artinGaloisDef_424 n ∧ ∀ j, ht ((c l b).coeff j) ≤ artinGaloisDef_424 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def IsArtinGaloisEqPred646 : Prop := SumStruct178 → MatrixDetCoeffStruct → CoeffNatDegSumStruct2

def IsArtinGaloisEqPred2198 : Prop := MatrixDetSumStruct20 → MatrixDetCoeffStruct → CoeffNatDegSumStruct6

def CoeffStruct30 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K),
  ∃ (h_step_hyp_29208 : CombinatoricsGraphNs10 k K) (e : Fin (h_step_hyp_29208.m + 1) ≃ Fin (𝓑.m + 1)), h_step_hyp_29208.t = 𝓑.t⁻¹ ∧
    (∀ l, h_step_hyp_29208.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, h_step_hyp_29208.d l = 𝓑.d (e l)) ∧
    (∀ f, h_step_hyp_29208.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, h_step_hyp_29208.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (h_step_hyp_29208.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def IsArtinGaloisEqPred1854 : Prop := SumStruct178 → MatrixDetSumStruct20 → MatrixDetCoeffStruct →
  CoeffNatDegStruct8 → IsArtinGaloisEqPred646 → IsArtinGaloisEqPred2198 → CoeffStruct30 → IsArtinGaloisEqPred1236

end Corollaries.Curves
