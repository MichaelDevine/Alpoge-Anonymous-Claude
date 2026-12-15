import Proofs.MatrixLinear.WCoreArithmeticNs4008

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex MvPolynomial MeasureTheory
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (AlgebraicNumbers)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure CoreArithmeticNs3798 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  matrix_linear_nonempty_lem_12 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def CoreArithmeticNs146 (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def FinrankSubmoduleAbsStruct2 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, CombinatoricsGraphNs186 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, CombinatoricsGraphNs186 (ρ * (B + ρ)) (v j)}
def MatrixLinearStruct282 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), CombinatoricsGraphNs12 X B k a b → ((∀ i, CombinatoricsGraphNs12 X B' k' (b · i) c) → CombinatoricsGraphNs12 X (B + k * B') (k * k') a c) ∧
    CombinatoricsGraphNs12 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ CombinatoricsGraphNs12 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, CombinatoricsGraphNs186 B' d → CombinatoricsGraphNs12 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, CombinatoricsGraphNs12 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def MvpolyPolyStruct108 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → CoreArithmeticNs3798 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, CoreArithmeticNs146 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    CombinatoricsGraphNs186 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ CombinatoricsGraphNs12 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def PolynomialRingsNs234 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgebraicNumbers) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def ConvexMeasureNs2124 (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ AlgebraicNumbers, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def mvpolyPolyDef_32 : Subfield ℂ := AlgebraicNumbers ⊔ Subfield.closure (Set.range t)
def IsArtinGaloisMemPred48 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, PolynomialRingsNs234 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def ArtinGaloisNs2632 {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ AlgebraicNumbers) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def matrixDef_2 {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def IsMvpolyPolyExpExistsPred12 : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def IsExpExistsPred16 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgebraicNumbers k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, PolynomialRingsNs234 t O → a ∈ O) →
  ConvexMeasureNs2124 t 2 (Real.exp B) a → CombinatoricsGraphNs12 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def IsMvpolyPolyIdealExistsPred158 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → IsArtinGaloisMemPred48 t δ 1 (mvpolyPolyDef_32 t) ∧ ∀ (E : IntermediateField (mvpolyPolyDef_32 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (mvpolyPolyDef_32 t) E → FiniteDimensional E E' → IsArtinGaloisMemPred48 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → IsArtinGaloisMemPred48 t δ (ν * μ) E'.toSubfield
def IsDiffOnDiffDerivExistsPred : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def IsMvpolyPolyTotDegExistsPred18 : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def IsFinrankExistsPred80 : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → ArtinGaloisNs2632 Q t f → ConvexMeasureNs2124 t L ((Q + L + 2) ^ c) (δ j f / f)
def IsArtinGaloisExistsPred258 : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, ArtinGaloisNs2632 Q t (x i)) → ArtinGaloisNs2632 Q x f →
  ArtinGaloisNs2632 ((Q + 2) ^ c) t f

section
variable (D : PolynomialRingsNs280)
abbrev deriv_eq_zero_lem : ℕ := matrixLinearDef_510 D.L D.y₀
def ComplexAnalyticNs18 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def matrix_eq_lem_36 (v : IsPolynomialRingsEqPred490 D.n ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def deriv_dvd_lem (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => matrix_eq_lem_36 D (β i) (s · j) y : Fin (deriv_eq_zero_lem D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ)
structure CoreArithmeticNs40 (Δ : ℕ) : Prop where
  pos : IsPolynomialRingsNeZeroPred D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, ConvexMeasureNs1122 (z y) (z y') → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y
  core_arithmetic_eq_lem_19028 : ∀ β, ComplexAnalyticNs18 D β → ∀ y ∈ D.X, ∃ J, deriv_dvd_lem D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.ArtinGaloisNs1316 M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < M' → (∀ i, D.ArtinGaloisNs1316 M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ deriv_eq_zero_lem D
  matrix_linear_prop_lem_1924 : ∀ β J, ∀ ε > 0, ComplexAnalyticNs18 D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K,
    ‖deriv_dvd_lem D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (deriv_eq_zero_lem D + 1) + 1)
  core_arithmetic_eq_zero_lem_48 : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  core_arithmetic_eq_lem_25296 : ∀ k f g φ, D.ArtinGaloisNs1316 M k f → D.ArtinGaloisNs1316 M k g → D.ComplexAnalyticNs154 φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def CoreArithmeticNs1166 (Q : ℕ) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.ArtinGaloisNs1316 M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def MatrixLinearNs596 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := ComplexAnalyticNs18 D β ∧ lam ≠ 0 ∧ ∃ S, CoreArithmeticNs1166 D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, CombinatoricsGraphNs186 B (l * z y i)) ∧ ∀ J, CombinatoricsGraphNs186 B (l ^ (w * (deriv_eq_zero_lem D + 1) + 1) * (lam * deriv_dvd_lem D β (fun x => z x ∘ J) y ^ w))
def GeneralPosition {κ : Type} (u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ)
    (δ : Fin (deriv_eq_zero_lem D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred u AlgebraicNumbers D.X ∧ D.X ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 D.X u AlgebraicNumbers y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = matrix_eq_lem_36 D (β i) (fun x => u x j / u x k) y
def IsArtinGaloisExistsPred380 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 B d ∧
  ∃ (J : Fin (deriv_eq_zero_lem D) → Fin r) (j₀ : Fin r), ∀ y δ, GeneralPosition D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (deriv_eq_zero_lem D) → ℂ,
    (∀ a j, ArtinGaloisNs2632 Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => matrixDef_2 δ (f a)
end
def IsPolynomialRingsEqPred1054 (P : ℕ → ∀ (D : PolynomialRingsNs280) {r : ℕ}, ℕ → ℕ → (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) r M w (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → CoreArithmeticNs40 D M w z Δ → P c D M w z Δ
def NcardNormAbsStruct : Prop := IsPolynomialRingsEqPred1054 fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r' → ℂ) (h g : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → CoreArithmeticNs1166 D M (k + k') S → (∀ i, D.ArtinGaloisNs1316 M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.ArtinGaloisNs1316 M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, CoreArithmeticNs86 B (u y) ∧ (g y ≠ 0 → CoreArithmeticNs86 B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, CombinatoricsGraphNs186 ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def IsPolynomialRingsExistsPred70 : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => ∀ r' (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → ComplexAnalyticNs18 D β →
  (Δ + 2) ^ c ≤ Q → CoreArithmeticNs1166 D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.ArtinGaloisNs1316 M (w * (w * (deriv_eq_zero_lem D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, CoreArithmeticNs86 B (z y) ∧ CoreArithmeticNs86 B (u y)) →
    ∃ lam, MatrixLinearNs596 D M w z β lam Q ((Δ + B + 2) ^ c)
def IsCompactMatrixEventuallyPred : Prop := IsPolynomialRingsEqPred1054 fun _ D r M _ z _ => ∀ β, ComplexAnalyticNs18 D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (deriv_eq_zero_lem D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, ConvexMeasureNs1122 (A *ᵥ z x) (A *ᵥ z y) →
    deriv_dvd_lem D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      ConvexMeasureNs1122 (A *ᵥ z x) p → x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K
def IsPolynomialRingsExistsPred436 : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    CombinatoricsGraphNs186 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ CombinatoricsGraphNs12 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (deriv_eq_zero_lem D + 1) + 1) (fun y => d * (lam * deriv_dvd_lem D β s y ^ w)) s
def IsCardTotDegValExistsPred (matrix_linear_exists_lem_198 : Bool) : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => (matrix_linear_exists_lem_198 → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B → IsArtinGaloisExistsPred380 D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def IsTendstoInjExistsPred : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, CombinatoricsGraphNs186 B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, CombinatoricsGraphNs186 ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def matrix_linear_exists_lem {κ : Type} (x : κ → ℂ) : Subfield ℂ := AlgebraicNumbers ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def MatrixLinearNs510 {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgebraicNumbers X ∧ ∀ y ∈ X,
    X ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X (fun y (p : κ × κ') => a y p.1 * b y p.2) AlgebraicNumbers y → ∃ E : IntermediateField (matrix_linear_exists_lem (b y)) ℂ,
      FiniteDimensional (matrix_linear_exists_lem (b y)) E ∧ IsGalois (matrix_linear_exists_lem (b y)) E ∧ Module.finrank (matrix_linear_exists_lem (b y)) E ∣ ν ∧ matrix_linear_exists_lem (a y) ≤ E.toSubfield
def MvpolyPolyAnalyticStruct4 (S : WittSubspaceNs1120) : Prop := ∀ (D D' : PolynomialRingsNs280) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  CoreArithmeticNs40 D M w z Δ → CoreArithmeticNs40 D' M' w' z' Δ → PolynomialRingsNs988 D M w ((S.C D).θ M) z → PolynomialRingsNs988 D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.MatrixLinearNs62 D α →
    (∀ i k, (α i k).den ∣ N) → MatrixLinearNs510 D'.X (fun y => z (coreArithmeticDef_224 α y)) z' ν ∧ MatrixLinearNs510 D'.X z' (fun y => z (coreArithmeticDef_224 α y)) ν
def IsDetLogAbsExistsPred : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_step_hyp_60558
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ Δ → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  CoreArithmeticNs40 D M w z Δ → CoreArithmeticNs40 D' M' w' z' Δ → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B → MatrixLinearNs596 D' M' w' z' β' h_step_hyp_60558 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.MatrixLinearNs62 D α → (∀ i k, (α i k).den ∣ N) →
    MatrixLinearNs510 D'.X (fun y => z (coreArithmeticDef_224 α y)) z' ν → MatrixLinearNs510 D'.X z' (fun y => z (coreArithmeticDef_224 α y)) ν →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (coreArithmeticDef_224 α y)) z'
def CoreArithmeticNs1856 : Prop := IsPolynomialRingsEqPred1054 fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ) (b : IsPolynomialRingsEqPred490 D.n ℝ → Fin n' → ℂ)
  (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → CoreArithmeticNs1166 D M ((Δ + 2) ^ c) S → (∀ i, D.ArtinGaloisNs1316 M k (a · i)) →
  (∀ i, D.ArtinGaloisNs1316 M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.ArtinGaloisNs1316 M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (deriv_eq_zero_lem D + 1) → _, CoreArithmeticNs146 D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, CoreArithmeticNs86 B (a y) ∧ CoreArithmeticNs86 B (b y) ∧ CoreArithmeticNs86 B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Δ + B + 2) ^ c) d ∧
    CoreArithmeticNs6 D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def IsIdealPrimeExistsPred32 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) (X : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : PolynomialRingsNs280, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.MatrixLinearNs62 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsPolynomialRingsNeZeroPred p.1 ∧ p.1.n = D.n ∧ IsMatrixPrimeNormExistsPred4 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, WittSubspaceNs304 p.1 p.2 t' t → SchemesCurvesNs922 D' B (t' 0) l' →
      coreArithmeticDef_224 l' y = y → IsMultiplicativeSpectrumPoint D' B y → ∃ l, SchemesCurvesNs922 p.1 ((X + B + 2) ^ c) (t 0) l ∧ coreArithmeticDef_224 l (coreArithmeticDef_224 p.2 y) = coreArithmeticDef_224 p.2 y ∧
        IsMultiplicativeSpectrumPoint p.1 ((X + B + 2) ^ c) (coreArithmeticDef_224 p.2 y)) ∧ ∃ j, D'.ComplexAnalyticNs154 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoreArithmeticNs40 p.1 M w z Δ →
        (∀ i, D'.ArtinGaloisNs1316 M (e * w) fun y => j y ^ w * z (coreArithmeticDef_224 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.ArtinGaloisNs1316 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 p.2 y)
def ArtinGaloisStruct224 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) (X M : ℕ), D.n ≤ n → 2 ≤ deriv_eq_zero_lem D → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.ArtinGaloisNs1316 M w f ↔ D.ComplexAnalyticNs154 f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.ArtinGaloisNs1316 M w (z · i)) → CoreArithmeticNs40 D M w z ((X + 2) ^ c)
def IsArtinGaloisLePred64 (S : WittSubspaceNs1120) : Prop := (∀ D₀, IsFinrankSubmoduleMatrixEqZeroPred D₀ → IsPolynomialRingsNeZeroPred D₀ → 2 ≤ deriv_eq_zero_lem D₀) → ArtinGaloisStruct224 → IsLinIndepExistsPred22 S → MvpolyPolyAnalyticStruct4 S → MatrixLinearStruct282 → IsPolynomialRingsExistsPred70 → IsPolynomialRingsExistsPred436 → IsDetLogAbsExistsPred → CoreArithmeticNs1856 →
  IsIdealPrimeExistsPred32 → IsLogCardExistsPred10 S

end PureShimura.W
