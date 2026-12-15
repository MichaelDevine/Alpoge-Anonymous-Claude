import Proofs.ArtinGalois.CoreArithmeticNs1450CoreArithmeticNs3170
import Proofs.PolynomialRings.WCombinatoricsGraphNs186
import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.ArtinGalois.EPolynomialRingsMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura.E
open Matrix Complex NumberField Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred ArtinGaloisNs72 IsFinrankSubmoduleMatrixEqZeroPred PolynomialRingsNs988 ComplexAnalyticNs64 CoreArithmeticNs6 CombinatoricsGraphNs186)
abbrev AlgClosureLoc10 := IntermediateField ℚ ℂ

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def CoreArithmeticNs92 (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.SchemesCurvesNs244 σ y y u
def ArtinGaloisNs452 (D : PolynomialRingsNs280) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0) → a = 0
def ArtinGaloisJoinNs (D : PolynomialRingsNs280) : Prop := IsPolynomialRingsNeZeroPred D ∧ ArtinGaloisNs72 D ∧ IsFinrankSubmoduleMatrixEqZeroPred D
variable (S : WittSubspaceNs1120)

def IsDiscrPrimeValExistsPred : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ c : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → MatrixLinearNs774 N (u N) 1
def IsArtinGaloisExistsPred26 : Prop := ∀ D₁ : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D₁ → (¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D₁.L D₁.y₀ g m)) →
  ∃ (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.ArtinGaloisNs1640 D (LinearMap.range ι.mulVecLin) ∧ ArtinGaloisJoinNs D ∧ IsMatrixPrimeNormExistsPred4 D₁ D ι 1 X
def IsFinrankExistsPred122 : Prop := ∀ (D D' : PolynomialRingsNs280) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').ArtinGaloisNs846 k' (coreArithmeticDef_224 α y) ∧
    (S.C D').PolynomialRingsNs56 k' (coreArithmeticDef_224 α y) ((Module.finrank ℚ k + η + 2) ^ c)
def IsMatrixIffPred4 : Prop := ∀ (D : PolynomialRingsNs280) U y, Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U → ∃ (D₁ : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  IsPolynomialRingsNeZeroPred D₁ ∧ Lie.CoreArithmeticNs40 D.L D₁.L φ ∧ (∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.matrixMatrixDef_34 φ *ᵥ D₁.y₀) * Lie.matrixMatrixDef_34 φ = 0 ∧
    ∀ k, (S.C D).ArtinGaloisNs846 k y → ∃ k', k ≤ k' ∧ (S.C D₁).ArtinGaloisNs846 k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u →
      (S.C D₁).SchemesCurvesNs244 σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → MatrixLinearNs774 N (u N * φ) (φ * u₁ N)
def WittSubspaceStruct140 : Prop := ∀ D₀ : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D₀ → ∀ f, ∃ c : ℕ, ∀ (F : AlgClosureLoc10) [NumberField F] [IsTotallyReal F] (j : CoreArithmeticNs1920 D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.IsMvpolyPolyExistsPred54 D₀, ∀ b ∈ W.IsMvpolyPolyExistsPred54 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* CoreArithmeticNs1920 D.n ℚ), IsPolynomialRingsNeZeroPred D ∧ D.n ≤ c ∧ IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.IsMvpolyPolyExistsPred54 D ∧ (∀ a ∈ W.IsMvpolyPolyExistsPred54 D₀, ι * a = ω (j a) * ι) ∧
    Set.range submoduleDef_248 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : IsPolynomialRingsEqPred490 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ submoduleDef_248 x} : Set (IsPolynomialRingsEqPred490 D.n ℚ))
def CoreArithmeticNs82 (D : PolynomialRingsNs280) (M w : ℕ) {r : ℕ} (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (z y) (z y') → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y) ∧
  (∀ M' k f, 0 < M' → D.ArtinGaloisNs1316 M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ matrixLinearDef_510 D.L D.y₀
def CoreArithmeticNs1250 : Prop := ∀ D₀, ArtinGaloisJoinNs D₀ → ∀ n, ∃ (c : ℕ) (r : PolynomialRingsNs280 → ℕ → ℕ)
  (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ CoreArithmeticNs82 D M w (z D M) ((X + 2) ^ c) ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (coreArithmeticDef_224 α y)) (z D' M')

def IsMatrixPrimeExistsPred6 : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def matrix_mem_lem_14 : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def val_prod_le_lem {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def IsPolynomialRingsIffPred30 : Prop := Lie.IsMatrixLinearPropPred20 fun {𝔤 _ _ H _} b => Lie.IsMatrixLinearPropPred20 fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ matrix_mem_lem_14 f) → ¬ Lie.Ab b'.A (val_prod_le_lem (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ matrix_mem_lem_14 f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.polynomial_rings_exists_lem ν = ⊤ ∧
      Module.finrank ℂ ↥(matrix_mem_lem_14 f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.polynomial_rings_exists_lem ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ matrix_mem_lem_14 f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def ArtinGaloisNs2082 (ε : ℝ) (A B : CoreArithmeticNs1920 n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def core_arithmetic_eq_lem_218 (α : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℚ_[l] := α.map Rat.cast
end
def CoreArithmeticNs1252 (D : PolynomialRingsNs280) (l M : ℕ) : Set (CoreArithmeticNs1920 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, CoreArithmeticNs3878 (l ^ j) α) ∧ Eqv l M α 1}
def IsMatrixLinearExistsPred80 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = matrixMatrixDef_106 γ.1 - 1}) → ∃ ε > 0, ∀ g : CoreArithmeticNs1920 D.n ℚ_[l], Lie.MatrixLinearNs34 D.L g →
    ArtinGaloisNs2082 ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, ArtinGaloisNs2082 ε' (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ.1)) g
def MvpolyPolyContStruct4 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : CoreArithmeticNs1920 D.n ℚ_[l]) (a : IsPolynomialRingsEqPred490 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.MatrixLinearNs34 D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ CoreArithmeticNs1252 D l M, ∃ (j : ℕ) (v v' : CoreArithmeticNs1920 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, coreArithmeticDef_224 τ x = x) ∧ Lie.MatrixLinearNs34 D.L v ∧ Lie.MatrixLinearNs34 D.L v' ∧ ArtinGaloisNs2082 ε v 1 ∧ ArtinGaloisNs2082 ε v' 1 ∧ core_arithmetic_eq_lem_218 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def IsMatrixLinearExistsPred252 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : IsPolynomialRingsEqPred490 D.n ℚ_[l]), ArtinGaloisNs452 D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ CoreArithmeticNs1252 D l M, ArtinGaloisNs2082 ε (core_arithmetic_eq_lem_218 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def IsMatrixLinearExistsPred636 : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, MatrixLinearNs1452.IsIdealExistsPred O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ MatrixLinearNs1452.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ MatrixLinearNs1452.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : CoreArithmeticNs1920 n K) a b ∈ O

def IsDiscrFinrankLogExistsPred14 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ∃ (k₀ : AlgClosureLoc10) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).ArtinGaloisNs846 k₀ y ∧ (S.C D).PolynomialRingsNs56 k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def IsMvpolyPolyExistsPred54 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (z : CoreArithmeticNs1920 D.n ℤ) : Prop := ∀ a, submoduleDef_248 a ∈ U → submoduleDef_248 (z *ᵥ a) ∈ U ∧
  ∀ b, submoduleDef_248 b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def IsAbelianHeightsLtPred4 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : ArtinGaloisNs2550 p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → CoreArithmeticNs1450.CoreArithmeticNs3170 (S.C D) v y
def CardStruct2 : Prop := ∀ D, ArtinGaloisJoinNs D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → CoreArithmeticNs3878 N δ → x ∈ D.X → (∀ y ∈ D.X, coreArithmeticDef_224 δ y = y ↔ y = x) →
  ∃ k, (S.C D).ArtinGaloisNs846 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).PolynomialRingsNs56 k x ((N + 2) ^ c)
def IsMatrixLinearExistsPred124 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.cen U
def MatrixLinearNs946 (D : PolynomialRingsNs280) (V : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  submoduleDef_248 t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ submoduleDef_248 t = 0 → ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0
def IsAbsExistsPred96 : Prop := ∀ D, ArtinGaloisJoinNs D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → D.CoreArithmeticNs236 U y →
  D.SchemesCurvesNs30 U B → IsMatrixLinearExistsPred124 D U → x ∈ D.submoduleAbsDef (D.cen U) y → MatrixLinearNs946 D (D.cen U) t x → |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).ArtinGaloisNs846 k' x ∧ (S.C D).PolynomialRingsNs56 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).SchemesCurvesNs244 σ y y u → (S.C D).SchemesCurvesNs244 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def IsFinrankNcardValLePred : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : ArtinGaloisNs2550 p) y γ, CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  CoreArithmeticNs1450.CoreArithmeticNs3170 (S.C D) v y → (S.C D).SchemesCurvesNs244 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → matrixLinearDef_768 D.n) (δ η : CoreArithmeticNs1920 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, coreArithmeticDef_224 η x = x) ∧ (∃ j, CoreArithmeticNs3878 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, ConvexMeasureSitesNs p M → w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ (∀ M', ConvexMeasureSitesNs p M' → M ∣ M' → MatrixLinearNs774 M (w M).1 (w M').1) ∧
      Eqv p M (matrixMatrixDef_106 (w M).1 * δ) (matrixMatrixDef_106 (γ M ^ e * (w M).1))
def MatrixLinearNs2246 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) τ, ¬ Real D U' ρ y τ
def IsFinrankSubmoduleAbsLePred : Prop := ∀ (D : PolynomialRingsNs280) y k U, (S.C D).ArtinGaloisNs846 k y → MatrixLinearNs2246 D U y → ∀ l (v : ArtinGaloisNs2550 l) (e : CoreArithmeticNs1920 D.n ℂ) (Z : IsPolynomialRingsEqPred490 D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, IsMvpolyPolyExistsPred54 D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 U : Set (IsPolynomialRingsEqPred490 D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, CoreArithmeticNs92 (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def MatrixLinearNs816 : Prop := ∀ (D : PolynomialRingsNs280) y k U, (S.C D).ArtinGaloisNs846 k y → MatrixLinearNs2246 D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → CoreArithmeticNs1920 D.n ℤ,
  (∀ j, IsMvpolyPolyExistsPred54 D U (e j) ∧ MatrixLinearNs774 (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, IsMvpolyPolyExistsPred54 D U z → ∃ t : ℤ, ∀ a, submoduleDef_248 a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, submoduleDef_248 a ∈ U → ∃ u, CoreArithmeticNs92 (S.C D) k y u ∧ ∀ b, submoduleDef_248 b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def artinGaloisDef_1054 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k η U, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → MatrixLinearNs2246 D U y →
  ∃ N, D.SchemesCurvesNs30 U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : IsArtinGaloisExistsPred504 ∧ IsAbsExistsPred70 ∧ ArtinGaloisStruct436 ∧ MvpolyPolyCoeffStruct26 ∧ WittSubspaceNs26 ∧ IsFinrankExistsPred106 ∧ IsZetaLseriesExistsPred2 ∧ IsMatrixLinearEqPred1402
  lie : Lie.IsFinrankClosedConvexExistsPred ∧ Lie.CoreArithmeticNs1244 ∧ Lie.MatrixLinearNs2598 ∧ Lie.MatrixLinearNs1244 ∧ Lie.IsMatrixLinearExistsPred480 ∧ Lie.IsPolynomialRingsExistsPred364 ∧ Lie.ArtinGaloisStruct8 ∧ Lie.IsSubmoduleExistsPred80 ∧ Lie.CoreArithmeticNs2082 ∧ IsPolynomialRingsIffPred30 ∧ WittSubspaceStruct140
  IsCoreArithmeticExistsPred526 : IsArtinGaloisExistsPred26 ∧ IsFinrankExistsPred122 S ∧ IsMatrixIffPred4 S ∧ Top.IsMatrixExistsPred16
  abs_exists_lem_148 : CoreArithmeticNs1450.IsPrimeExistsPred156 ∧ CoreArithmeticNs1450.IsPrimeExistsPred8 S ∧ CoreArithmeticNs1450.IsConvexMeasureEqPred220 S ∧ CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S ∧ CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S ∧ IsDiscrPrimeValExistsPred S
  w : CoreArithmeticNs1250 S ∧ W.GaloisFinrankStruct2
def IsLinearRecurrenceEqPred48 : Prop := IsDedekindZetaDiffOnDiffExistsPred → CoreArithmeticNs1450.IsPrimeExistsPred8 S → IsFinrankNcardValLePred S
def IsMatrixLinearEqPred1140 : Prop := Ext S → PolynomialRingsMapsNs → CardStruct → IsDetIffPred8 → IsMatrixLinearExistsPred80 → MvpolyPolyContStruct4 → IsMatrixLinearExistsPred252 → IsMatrixLinearExistsPred636 → IsDiscrFinrankLogExistsPred14 S → IsAbelianHeightsLtPred4 S → CardStruct2 S → IsFinrankSubmoduleAbsLePred S
def IsLinearRecurrenceEqPred110 : Prop := Ext S → CardStruct → IsAbsExistsPred96 S
def IsMatrixLinearEqPred1910 : Prop := Ext S → IsFinrankSubmoduleAbsLePred S → MatrixLinearNs816 S
def IsMatrixLinearEqPred332 : Prop := Ext S → IsDedekindZetaDiffOnDiffExistsPred → PolynomialRingsMapsNs → IsIdealIffPred6 → CardStruct → IsDetIffPred8 → IsMatrixPrimeExistsPred6 → IsMatrixLinearEqPred740 → IsMatrixLinearExistsPred252 → IsDiscrFinrankLogExistsPred14 S → IsAbelianHeightsLtPred4 S → CardStruct2 S → IsAbsExistsPred96 S →
  IsFinrankNcardValLePred S → IsFinrankSubmoduleAbsLePred S → MatrixLinearNs816 S → artinGaloisDef_1054 S
end PureShimura.E
