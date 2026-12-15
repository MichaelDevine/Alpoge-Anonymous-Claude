import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1772
open Matrix Complex Filter Topology Asymptotics
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs CoreArithmeticNs28 CoreArithmeticNs24)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 Le CoreArithmeticNs6 CoreArithmeticNs40 PolynomialRingsNs988 ComplexAnalyticNs64)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
open E (AlgClosureLoc10 CoreArithmeticNs92)
open PolynomialRingsNs606 (MatrixLinearNs898 IsLinearRecurrenceMemPred2 ConvexMeasureCellNs8 CoreArithmeticNs2236 IsLogExistsPred14)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (AlgebraicNumbers)

def MatrixLinearNs1980 : Prop := ∀ p (v : ArtinGaloisNs2550 p) (k : AlgClosureLoc10) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ CoreArithmeticNs86 H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def CoreArithmeticStruct138 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ AlgebraicNumbers, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ CombinatoricsGraphNs12 X B k (fun x => d * a x) b
def IsDerivNormIffPred : Prop := (∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) f, ∀ v ∈ c.Ω, ∀ m,
    CoreArithmeticNs28 D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def submoduleDef_258 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.SchemesCurvesNs244 σ y y' u → (∀ i, D.ArtinGaloisNs1316 N w (F i) ∧ D.ArtinGaloisNs1316 N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.IsMatrixLinearExistsPred124 σ u N x x' → ConvexMeasureNs1122 (fun i => σ (F i x)) fun i => F' i x') → ∀ i, CoreArithmeticNs28 D (F i) y m → CoreArithmeticNs28 D (F' i) y' m
def IsCoreArithmeticExistsPred452 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) N k, 0 < N → 3 ∣ N → AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.SchemesCurvesNs244 σ y y' u → D.ArtinGaloisNs1316 N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.ArtinGaloisNs1316 N (k * (r * κ)) f' ∧ ∀ x x', C.IsMatrixLinearExistsPred124 σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def IsMvpolyPolyExistsPred230 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → IsPolynomialRingsEqPred490 D.n ℝ → ℂ),
  (∀ i, D.ArtinGaloisNs1316 N k fun x => θ x i) → (∀ i, D.ComplexAnalyticNs154 (ψ i) ∧ CombinatoricsGraphNs12 D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < e ∧
    D.ArtinGaloisNs1316 N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∃ i, ψ i (arithmeticAction γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∃ i, CoreArithmeticNs28 D (ψ i) (arithmeticAction γ x) m) → CoreArithmeticNs28 D f x (r * (e * m))
def ConvexMeasureGenNs (D : PolynomialRingsNs280) (p E N : ℕ) : Set (CoreArithmeticNs1920 D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ CoreArithmeticNs3878 (p ^ j) g) ∧ Eqv p N g 1}
def IsFinrankPrimeValExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ ConvexMeasureGenNs D p E N, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ.1 * g * matrixMatrixDef_106 γ⁻¹.1 ∈ ConvexMeasureGenNs D p E N ∧ (γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N → matrixMatrixDef_106 γ.1 * g ∈ ConvexMeasureGenNs D p E N)) ∧
  ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ ConvexMeasureGenNs D p E N ∧
    ∀ g ∈ ConvexMeasureGenNs D p E N, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∃ g₀ ∈ s, g = matrixMatrixDef_106 γ.1 * g₀
def IsArtinGaloisExistsPred218 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y u (p E N : ℕ), p.Prime → ConvexMeasureSitesNs p N → C.SchemesCurvesNs244 σ y y u →
  ∀ g' ∈ ConvexMeasureGenNs D p E N, ∃ g ∈ ConvexMeasureGenNs D p E N, C.IsMatrixLinearExistsPred124 σ u N (coreArithmeticDef_224 g y) (coreArithmeticDef_224 g' y)

variable (S : WittSubspaceNs1120)
def IsFinrankExistsPred72 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : ArtinGaloisNs2550 p) (E n w m : ℕ) (ψ : Fin n → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), ConvexMeasureSitesNs p N →
  (S.C D).ArtinGaloisNs846 k x → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  CoreArithmeticNs24 (S.C D) v E N x y → (∀ i, D.ComplexAnalyticNs154 (ψ i) ∧ CombinatoricsGraphNs12 D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ u u₀, CoreArithmeticNs92 (S.C D) k y u → CoreArithmeticNs92 (S.C D) k x u₀ → MatrixLinearNs774 N (u N * γ.1) (u₀ N) →
    ∃ i, CoreArithmeticNs28 D (ψ i) (arithmeticAction γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ ConvexMeasureGenNs D p E N, ∃ i, ψ i (coreArithmeticDef_224 g y) = 0
def IsCoreArithmeticEqPred1884 : Prop := MatrixLinearNs1980 → submoduleDef_258 → IsCoreArithmeticExistsPred452 → IsMvpolyPolyExistsPred230 → IsFinrankPrimeValExistsPred → IsArtinGaloisExistsPred218 → IsLogExistsPred14 S → IsFinrankExistsPred72 S

def PolynomialRingsNs1260 {D₀ D : PolynomialRingsNs280} {inf_place_fld_8 κ : Type} [Fintype inf_place_fld_8] (θ : IsPolynomialRingsEqPred490 D₀.n ℝ → inf_place_fld_8 → ℂ) (z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (α : MatrixLinearNs898 D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.ComplexAnalyticNs154 j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, CombinatoricsGraphNs12 D₀.X B w' (fun x => j x * z (coreArithmeticDef_224 α x) i ^ w) θ
def IsMatrixLePred6 : Prop := ∀ (D₀ D : PolynomialRingsNs280) (inf_place_fld_8 κ : Type) [Fintype inf_place_fld_8] [Fintype κ] (θ : _ → inf_place_fld_8 → ℂ) (z : _ → κ → ℂ) (α : MatrixLinearNs898 D₀ D) w w' B,
  PolynomialRingsNs1260 θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (coreArithmeticDef_224 α x) ≠ 0 → CoreArithmeticNs86 η (θ x) → CoreArithmeticNs86 (B + w' * η) (z (coreArithmeticDef_224 α x))) ∧
    ∀ k B' F, D.ComplexAnalyticNs154 F → CombinatoricsGraphNs12 D.X B' k F z → ∃ ψ, D₀.ComplexAnalyticNs154 ψ ∧ CombinatoricsGraphNs12 D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (coreArithmeticDef_224 α x) = 0) ∧ ∀ m, CoreArithmeticNs28 D F (coreArithmeticDef_224 α x) m → CoreArithmeticNs28 D₀ ψ x m
def WittSubspaceNs1056 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) : Prop := ∃ y ∈ D.X, ∃ η, CoreArithmeticNs86 η (C.θ 3 y)
def CardCoeffStruct2 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) r w (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ, WittSubspaceNs1056 C → CoreArithmeticNs40 D 3 w z Δ → PolynomialRingsNs988 D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ CoreArithmeticNs6 D.X B d k w (fun x => ρ • z x) (C.θ 3)
def CoreArithmeticNs1250 : Prop := ∀ D₀, ArtinGaloisNs72 D₀ → WittSubspaceNs1056 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  ∃ (r w : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), CoreArithmeticNs40 D 3 w z ((X + 2) ^ c) ∧ PolynomialRingsNs988 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, IsMatrixPrimeNormExistsPred4 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      PolynomialRingsNs1260 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def IsCoreArithmeticEqPred398 : Prop := CoreArithmeticNs3740.MatrixLinearStruct282 → CardCoeffStruct2 → IsMatrixLePred6 → CoreArithmeticNs3740.IsLogCardExistsPred10 S → CoreArithmeticNs1250 S ∧ IsLogExistsPred14 S

def IsCardSumExistsPred8 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) Γ M Z Ξ, D.n ≤ n → ConvexMeasureCellNs8 D Γ M → CoreArithmeticNs2236 D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ matrixLinearDef_510 D.L D.y₀) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ i, IsLinearRecurrenceMemPred2 D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, CoreArithmeticNs28 D (fun x => ∑ i, a i * f i x) y k) → a = 0

end PureShimura.MatrixLinearNs1772
