module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Arithmetic2.V Finset

structure MatrixLinearDefsNs4 (R M : Type) [CommRing R] [Algebra ℚ R] where
  V : (M → ℤ) → ℝ → Submodule ℚ R
  mono : ∀ α ρ ρ', ρ ≤ ρ' → V α ρ ≤ V α ρ'
  one_mem : 1 ∈ V 0 0
  mul_mem : ∀ α β ρ ρ' a b, a ∈ V α ρ → b ∈ V β ρ' → a * b ∈ V (α + β) (ρ + ρ')

section Defs
variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M)

def MatrixLinearDefsNs4.Poly {J : Type} (wt : J → M → ℤ) (H : MvPolynomial J R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j n => n • wt j) ρ

def MatrixLinearDefsNs4.WittSubspaceNs56 (s : ℕ) (f : PowerSeries R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ m : ℕ, PowerSeries.coeff m f ∈ S.V α (ρ + m / s)

def mvpolyPolyDerivDef_50 {A J : Type} [Fintype J] (v : J → A → R) (H : MvPolynomial A R) : MvPolynomial J R :=
  MvPolynomial.aeval (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H

def matrixDetDef_28 (a : ℕ → R) (D : ℕ) : R := (Matrix.of fun i j : Fin D => a (i + j + 1)).det

def matrixLinearDef_1572 (a : R) : PowerSeries R := PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a ^ m

def matrixLinearDef_1362 (a : R) (n : ℕ) : PowerSeries R := PowerSeries.monomial n (((n.factorial : ℚ)⁻¹) • a ^ n)

structure MatrixLinearStruct350 [Fintype M] (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R)
    (γ χ : M → ℕ → PowerSeries R) : Prop where
  const : PowerSeries.constantCoeff κ = 1
  principal : ∀ n i k, PowerSeries.X ^ n ∣ γ i k - ∑ j ∈ range n, χ i j * matrixLinearDef_1362 (c i) (k + 1 + j)
  regular : ∀ n i j, PowerSeries.X ^ n ∣ (if j = 0 then κ else 0) +
    ∑ l, ∑ k ∈ range n, γ l k * PowerSeries.C (A l k i j) - ∑ e ∈ range n, χ i (j + e) * matrixLinearDef_1362 (c i) e
end Defs

structure SchemesCurvesNs554 {L A : Type} [Field L] (W : Submodule L (A → L)) (n : ℕ) (ℋ : Finset (MvPolynomial A L)) : Prop where
  homogeneous : ∀ H ∈ ℋ, H.IsHomogeneous n
  invariant : ∀ H ∈ ℋ, ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H
  zeros : ∀ y : A → AlgebraicClosure L, (∀ H ∈ ℋ, MvPolynomial.aeval y H = 0) →
    y ∈ Submodule.span (AlgebraicClosure L) ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L)))

def MatrixDetSumStruct12 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ),
  (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j)) → Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i))

def CoeffStruct26 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M) (J : Type) (wt : J → M → ℤ),
  ∃ S' : MatrixLinearDefsNs4 (MvPolynomial J R) M, ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ

def MatrixLinearStruct332 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M) (s : ℕ),
  ∃ S' : MatrixLinearDefsNs4 (PowerSeries R) M, ∀ α ρ f, f ∈ S'.V α ρ ↔ S.WittSubspaceNs56 s f α ρ

def SurjNormStruct : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M] (S : MatrixLinearDefsNs4 R M)
  (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R) (ρ s n : ℕ), 0 < s →
  MatrixLinearStruct350 c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) ρ) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      S.WittSubspaceNs56 s θ 0 (Fintype.card M * ρ ^ 2 * s) ∧ ∀ (l : M) (k : ℕ), k < n →
        S.WittSubspaceNs56 s (δ l k) (Pi.single l (-(k + 1) : ℤ)) (Fintype.card M * ρ ^ 2 * s) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def CoeffStruct12 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M) (s D : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  S.WittSubspaceNs56 s P 0 ρ → S.WittSubspaceNs56 s Q 0 ρ →
    matrixDetDef_28 (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * (ρ + 2 * D / s))

def PolyMatrixDetStruct : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ : ℕ),
  (∀ D, D₀ ≤ D → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q ≠ 0 ∧ (Q : PowerSeries L) * f = P

def MatrixLinearNs2888 : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Y Z : Matrix ι ι R), Z.map D = Y * Z → D Z.det = Y.trace * Z.det

def MvpolyPolyStruct412 : Prop := ∀ (L A J : Type) [Field L] [Fintype A] (H : J → MvPolynomial A L) (e : J → ℕ),
  (∀ j, 0 < e j ∧ (H j).IsHomogeneous (e j)) →
  (∀ y : A → AlgebraicClosure L, (∀ j, MvPolynomial.aeval y (H j) = 0) → y = 0) →
    ∃ (n : ℕ) (ℋ : Finset (MvPolynomial A L)), 0 < n ∧ SchemesCurvesNs554 ⊥ n ℋ ∧ ∀ G ∈ ℋ, ∃ j a, e j * a = n ∧ G = H j ^ a

def WittSubspaceStruct176 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] (W : Submodule L (A → L)) (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : A → L), SchemesCurvesNs554 W n ℋ → v ∉ W →
    ∃ h_step_hyp_15582, SchemesCurvesNs554 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_hyp_15582 ∧
      ∀ (M J : Type) [Fintype J] (S : MatrixLinearDefsNs4 L M) (wt : J → M → ℤ) (u : J → A → L) (j : J) (α : M → ℤ) (ρ : ℝ),
        u j = v → (∀ H ∈ ℋ, S.Poly wt (mvpolyPolyDerivDef_50 u H) α ρ) →
          ∀ H ∈ h_step_hyp_15582, S.Poly wt (mvpolyPolyDerivDef_50 u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ)

def CombinatoricsGraphNs612 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] [DecidableEq A] (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : Basis A L (A → L)) (a : A), 0 < n → SchemesCurvesNs554 ⊥ n ℋ →
    ∃ (c : L) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧ (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧
      ∀ (M J : Type) [Fintype J] (S : MatrixLinearDefsNs4 L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        0 ≤ η → (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (mvpolyPolyDerivDef_50 u H) 0 (η * n)) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m)

def IsCoreArithmeticExistsPred156 : Prop := ∀ (L M : Type) [Field L] [CharZero L] [Fintype M] (𝒢 : Set (L × (M → ℤ) × ℝ)) (y : L)
  (α : M → ℤ) (ρ : ℝ), (∀ S : MatrixLinearDefsNs4 L M, (∀ g ∈ 𝒢, g.1 ∈ S.V g.2.1 g.2.2) → y ∈ S.V α ρ) →
    ∃ (h_step_hyp_54960 : Finset (L × (M → ℤ) × ℝ)) (Γ : Finset L) (N : ℕ), ↑h_step_hyp_54960 ⊆ 𝒢 ∧ 0 < N ∧
      ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 L F), (∀ g ∈ Γ, g ∈ z.A) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ),
        (∀ i, 0 < μ i) → 1 ≤ ν → (∀ g ∈ h_step_hyp_54960, w (z.val g.1) ≤ (∏ i, μ i ^ g.2.1 i) * ν ^ g.2.2) →
          w (N * z.val y) ≤ N ^ 2 * ((∏ i, μ i ^ α i) * ν ^ ρ) ∧
            (IsNonarchimedean w → w (N * z.val y) ≤ (∏ i, μ i ^ α i) * ν ^ ρ)

def IsMatrixLinearEqPred1606 : Prop := MatrixDetSumStruct12 → MatrixLinearStruct332 → SurjNormStruct
def IsMatrixLinearEqPred442 : Prop := MatrixDetSumStruct12 → CoeffStruct12
def PolynomialRingsShiftNs2 : Prop := MatrixDetSumStruct12 → CoeffStruct26 → WittSubspaceStruct176
def MatrixLinearNs2188 : Prop := WittSubspaceStruct176 → CombinatoricsGraphNs612

end Corollaries.Curves
