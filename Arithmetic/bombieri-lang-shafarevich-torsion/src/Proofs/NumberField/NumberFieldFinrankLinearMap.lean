import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.NumberField.NumberFieldLinIndep
import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open AuxNs1944 AuxNs2092.K aux_sym_1701 Module NumberField AuxNs4304 AuxNs4304.AuxNs108
open aux_sym_5167.aux_sym_6953 (AuxNs6036 AuxNs1953)
open aux_sym_5167.aux_sym_6953.AuxNs108 (aux_sym_280 AuxNs5938 auxDef_8468 auxDef_197 aux_sym_363 complexSumDef_61 AuxNs5120)
def aux_sym_326 (G : ℕ) : ℕ := 4 * (auxDef_1742 G 4).factorial
def numberFieldFinrankComplexDef_3 : Prop := ∀ [Algebra Q ℂ] (K L : aux_decl_563) [NumberField K] [NumberField L] (A : AuxNs6036 K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), aux_sym_280 A L W ι G δ n → A.dim ≠ 0 → ∀ (m : AuxNs1953 K A.auxDef_212 A.dim) (H : ℝ), m.AuxNs315 →
    aux_sym_5167.aux_sym_6953.AuxNs4886.auxDef_326 m H → AuxNs5120 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def algHomPrimeDef_4 : Prop := aux_sym_384 fun {K _ A _} c => ∃ (s : AuxNs2662 c) (z : AuxNs4635 (8 * A.dim) (aux_sym_326 (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : AuxNs181 K) (p : ℕ), p.Prime → ¬ p ∣ aux_sym_326 (8 * A.dim) →
    (∀ (n : ℕ) (P : AuxStruct92 A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def numberFieldFinrankAlgHomDef_28 : Prop := ∀ (K L : aux_decl_563) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    AuxNs6036.AuxNs3302 w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def auxDef_5469 : Prop := numberFieldComplexDef_7 fun G _ L _ z => ∀ f, AuxNs670 z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ aux_sym_8248 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ complexSumDef_61 (matrixComplexDef_130 z.Ω) n ∧
    ∃ u₀ l Φ, aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 (matrixComplexDef_130 z.Ω) f L (auxDef_1742 G 4) n u₀ l Φ
def auxDef_12220 : Prop := auxDef_2564 fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.aux_decl_252 (aux_sym_363 K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, AuxNs5938 σ s.k → (∀ b, ∃ b', auxDef_8468 (matrixComplexDef_130 s.W) σ b b') ∧
      (∀ b b' c c', auxDef_8468 (matrixComplexDef_130 s.W) σ b b' → auxDef_8468 (matrixComplexDef_130 s.W) σ c c' → auxDef_8468 (matrixComplexDef_130 s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', auxDef_8468 (matrixComplexDef_130 s.W) σ b b' → auxDef_197 (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', auxDef_197 σ a a' → auxDef_8468 (matrixComplexDef_130 s.W) σ (up a) (up a')
def auxDef_10081 : Prop := auxDef_2564 fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → AuxNs670 s.W f → aux_sym_5167.aux_sym_6953.AuxNs108.auxDef_230 (matrixComplexDef_130 s.W) (8 * A.dim) → complexSumDef_61 (matrixComplexDef_130 s.W) n →
    (∃ u₀ l Φ, aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 (matrixComplexDef_130 s.W) f s.k (auxDef_1742 (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (aux_sym_280 A s.k (V (Fin (8 * A.dim))) (aux_sym_6119 (Fin (8 * A.dim)) 4) (8 * A.dim) (auxDef_1742 (8 * A.dim) 4) n)
def auxDef_3761 : Prop := numberFieldFinrankComplexDef_3 → Poly.AuxNs4035 → Poly.auxDef_9782

end aux_sym_3085
