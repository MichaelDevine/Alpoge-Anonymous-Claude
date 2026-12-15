import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex
open MatrixLinearNs2372 (ConvexMeasureNs1122)

def CombinatoricsGraphNs186 (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def CombinatoricsGraphNs12 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def coreArithmeticDef_224 {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def IsMatrixMatrixExistsPred24 {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def IsMatrixPrimeNormExistsPred4 (D₀ D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := IsMatrixMatrixExistsPred24 N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, coreArithmeticDef_224 ι y ∈ D.X) ∧ |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : CoreArithmeticNs1920 D.n ℚ) (x : IsPolynomialRingsEqPred490 D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def artin_galois_iff_lem_86 {m : ℕ} (A : CoreArithmeticNs1920 m ℚ) : CoreArithmeticNs1920 m ℝ := A.map (Rat.cast : ℚ → ℝ)
def IsMvpolyPolyExistsPred54 (D : PolynomialRingsNs280) : Set (CoreArithmeticNs1920 D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : PolynomialRingsNs280) (m : ℕ) (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ) (z : CoreArithmeticNs1920 m ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ)
    (e : Fin 2 → CoreArithmeticNs1920 m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * artin_galois_iff_lem_86 ψ + artin_galois_iff_lem_86 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ ∃ ω ∈ IsMvpolyPolyExistsPred54 D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ IsMvpolyPolyExistsPred54 D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.MatrixLinearNs62 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (t i) y = y → ((2 : ℝ) • ∑ k, y k • artin_galois_iff_lem_86 (ρ k) + z) ^ 2 * artin_galois_iff_lem_86 (e i) = -artin_galois_iff_lem_86 (e i) ∧
    ∀ v, artin_galois_iff_lem_86 (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (artin_galois_iff_lem_86 ψ * ((2 : ℝ) • ∑ k, y k • artin_galois_iff_lem_86 (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (t i) y = y → ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v →
    ((∑ k, v k • artin_galois_iff_lem_86 (ρ k)) ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, coreArithmeticDef_224 (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0
def ArtinGaloisNs72 (D : PolynomialRingsNs280) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def IsPolynomialRingsNeZeroPred (D : PolynomialRingsNs280) : Prop := D.y₀ ≠ 0 ∧ ∀ U : MatrixLinearNs1520 D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def IsMatrixLinearExistsPred224 : Prop := ∀ D : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → ∃ D₀ ι X, IsPolynomialRingsNeZeroPred D₀ ∧ IsMatrixPrimeNormExistsPred4 D D₀ ι 1 X ∧ ArtinGaloisNs72 D₀
def MatrixLinearReductionNs (D : PolynomialRingsNs280) (Z : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a))
def IsFinrankSubmoduleMatrixEqZeroPred (D₀ : PolynomialRingsNs280) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → ∀ Z y, MatrixLinearReductionNs D Z y →
  ∃ α N, D.MatrixLinearNs62 D α ∧ IsMatrixMatrixExistsPred24 N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((coreArithmeticDef_224 α (coreArithmeticDef_224 ι D₀.y₀) - y) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (coreArithmeticDef_224 α (coreArithmeticDef_224 ι D₀.y₀) - y)) ≤ 1
def ComplexAnalyticNs64 (D : PolynomialRingsNs280) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (Ξ : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (B : ℝ)
    (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (matrixLinearDef_510 D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (matrixLinearDef_510 D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 B d ∧ ∀ i, CombinatoricsGraphNs12 D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, CombinatoricsGraphNs186 B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def CoreArithmeticNs6 {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, CombinatoricsGraphNs12 X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, CombinatoricsGraphNs12 X B w (fun y => d * b y i ^ w') a
def PolynomialRingsNs988 (D : PolynomialRingsNs280) (M w : ℕ) {κ κ' : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (z : IsPolynomialRingsEqPred490 D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.ArtinGaloisNs1316 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def IsLogCardExistsPred10 (S : WittSubspaceNs1120) : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ArtinGaloisNs72 D₀ → IsFinrankSubmoduleMatrixEqZeroPred D₀ → ∀ n, ∃ (c : ℕ) (r : PolynomialRingsNs280 → ℕ → ℕ)
  (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (coreArithmeticDef_224 α y)) (z D' M')
abbrev MatrixLinearNs36 (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def IsNormSumProdExistsPred : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : MatrixLinearNs36 e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : MatrixLinearNs36 e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : MatrixLinearNs36 e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def LinearRecurrenceNs140 {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def IsCompactNormExistsPred : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  LinearRecurrenceNs140 ρ α f → LinearRecurrenceNs140 ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def GaloisFinrankStruct2 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def NormStruct12 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end PureShimura.W
