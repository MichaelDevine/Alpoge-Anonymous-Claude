module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Module aux_sym_5167.V Finset

structure AuxNs4650 (R M : Type) [CommRing R] [Algebra ℚ R] where
  V : (M → ℤ) → ℝ → Submodule ℚ R
  mono : ∀ α ρ ρ', ρ ≤ ρ' → V α ρ ≤ V α ρ'
  one_mem : 1 ∈ V 0 0
  mul_mem : ∀ α β ρ ρ' a b, a ∈ V α ρ → b ∈ V β ρ' → a * b ∈ V (α + β) (ρ + ρ')

section Defs
variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M)

def AuxNs4650.Poly {J : Type} (wt : J → M → ℤ) (H : MvPolynomial J R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j n => n • wt j) ρ

def AuxNs4650.AuxNs347 (s : ℕ) (f : PowerSeries R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ m : ℕ, PowerSeries.coeff m f ∈ S.V α (ρ + m / s)

def aux_sym_6637 {A J : Type} [Fintype J] (v : J → A → R) (H : MvPolynomial A R) : MvPolynomial J R :=
  MvPolynomial.aeval (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H

def matrixDetDef_10 (a : ℕ → R) (D : ℕ) : R := (Matrix.of fun i j : Fin D => a (i + j + 1)).det

def powerSeriesDef_32 (a : R) : PowerSeries R := PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a ^ m

def powerSeriesDef_25 (a : R) (n : ℕ) : PowerSeries R := PowerSeries.monomial n (((n.factorial : ℚ)⁻¹) • a ^ n)

structure PowerSeriesSumStruct [Fintype M] (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R)
    (γ χ : M → ℕ → PowerSeries R) : Prop where
  const : PowerSeries.constantCoeff κ = 1
  principal : ∀ n i k, PowerSeries.X ^ n ∣ γ i k - ∑ j ∈ range n, χ i j * powerSeriesDef_25 (c i) (k + 1 + j)
  regular : ∀ n i j, PowerSeries.X ^ n ∣ (if j = 0 then κ else 0) +
    ∑ l, ∑ k ∈ range n, γ l k * PowerSeries.C (A l k i j) - ∑ e ∈ range n, χ i (j + e) * powerSeriesDef_25 (c i) e
end Defs

structure AuxNs3886 {L A : Type} [Field L] (W : Submodule L (A → L)) (n : ℕ) (ℋ : Finset (MvPolynomial A L)) : Prop where
  homogeneous : ∀ H ∈ ℋ, H.IsHomogeneous n
  invariant : ∀ H ∈ ℋ, ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H
  zeros : ∀ y : A → AlgebraicClosure L, (∀ H ∈ ℋ, MvPolynomial.aeval y H = 0) →
    y ∈ Submodule.span (AlgebraicClosure L) ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L)))

def matrixDetSumDef_12 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ),
  (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j)) → Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i))

def aux_decl_931 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M) (J : Type) (wt : J → M → ℤ),
  ∃ S' : AuxNs4650 (MvPolynomial J R) M, ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ

def powerSeriesDef_27 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M) (s : ℕ),
  ∃ S' : AuxNs4650 (PowerSeries R) M, ∀ α ρ f, f ∈ S'.V α ρ ↔ S.AuxNs347 s f α ρ

def auxDef_242 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M] (S : AuxNs4650 R M)
  (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R) (ρ s n : ℕ), 0 < s →
  PowerSeriesSumStruct c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) ρ) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      S.AuxNs347 s θ 0 (Fintype.card M * ρ ^ 2 * s) ∧ ∀ (l : M) (k : ℕ), k < n →
        S.AuxNs347 s (δ l k) (Pi.single l (-(k + 1) : ℤ)) (Fintype.card M * ρ ^ 2 * s) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def powerSeriesCoeffDef_4 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M) (s D : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  S.AuxNs347 s P 0 ρ → S.AuxNs347 s Q 0 ρ →
    matrixDetDef_10 (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * (ρ + 2 * D / s))

def polyPowerSeriesMatrixDef : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ : ℕ),
  (∀ D, D₀ ≤ D → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q ≠ 0 ∧ (Q : PowerSeries L) * f = P

def AuxNs6846 : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Y Z : Matrix ι ι R), Z.map D = Y * Z → D Z.det = Y.trace * Z.det

def mvpolyFinsetAevalDef_12 : Prop := ∀ (L A J : Type) [Field L] [Fintype A] (H : J → MvPolynomial A L) (e : J → ℕ),
  (∀ j, 0 < e j ∧ (H j).IsHomogeneous (e j)) →
  (∀ y : A → AlgebraicClosure L, (∀ j, MvPolynomial.aeval y (H j) = 0) → y = 0) →
    ∃ (n : ℕ) (ℋ : Finset (MvPolynomial A L)), 0 < n ∧ AuxNs3886 ⊥ n ℋ ∧ ∀ G ∈ ℋ, ∃ j a, e j * a = n ∧ G = H j ^ a

def auxDef_7446 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] (W : Submodule L (A → L)) (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : A → L), AuxNs3886 W n ℋ → v ∉ W →
    ∃ h_step_13755, AuxNs3886 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_13755 ∧
      ∀ (M J : Type) [Fintype J] (S : AuxNs4650 L M) (wt : J → M → ℤ) (u : J → A → L) (j : J) (α : M → ℤ) (ρ : ℝ),
        u j = v → (∀ H ∈ ℋ, S.Poly wt (aux_sym_6637 u H) α ρ) →
          ∀ H ∈ h_step_13755, S.Poly wt (aux_sym_6637 u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ)

def AuxNs3896 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] [DecidableEq A] (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : Basis A L (A → L)) (a : A), 0 < n → AuxNs3886 ⊥ n ℋ →
    ∃ (c : L) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧ (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧
      ∀ (M J : Type) [Fintype J] (S : AuxNs4650 L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        0 ≤ η → (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (aux_sym_6637 u H) 0 (η * n)) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m)

def auxDef_4072 : Prop := ∀ (L M : Type) [Field L] [CharZero L] [Fintype M] (𝒢 : Set (L × (M → ℤ) × ℝ)) (y : L)
  (α : M → ℤ) (ρ : ℝ), (∀ S : AuxNs4650 L M, (∀ g ∈ 𝒢, g.1 ∈ S.V g.2.1 g.2.2) → y ∈ S.V α ρ) →
    ∃ (h_step_48657 : Finset (L × (M → ℤ) × ℝ)) (Γ : Finset L) (N : ℕ), ↑h_step_48657 ⊆ 𝒢 ∧ 0 < N ∧
      ∀ (F : Type) [Field F] (z : AuxStruct13 L F), (∀ g ∈ Γ, g ∈ z.A) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ),
        (∀ i, 0 < μ i) → 1 ≤ ν → (∀ g ∈ h_step_48657, w (z.val g.1) ≤ (∏ i, μ i ^ g.2.1 i) * ν ^ g.2.2) →
          w (N * z.val y) ≤ N ^ 2 * ((∏ i, μ i ^ α i) * ν ^ ρ) ∧
            (IsNonarchimedean w → w (N * z.val y) ≤ (∏ i, μ i ^ α i) * ν ^ ρ)

def auxDef_11438 : Prop := matrixDetSumDef_12 → powerSeriesDef_27 → auxDef_242
def auxDef_3630 : Prop := matrixDetSumDef_12 → powerSeriesCoeffDef_4
def AuxNs6156 : Prop := matrixDetSumDef_12 → aux_decl_931 → auxDef_7446
def AuxNs5325 : Prop := auxDef_7446 → AuxNs3896

end AuxNs3019.AuxNs6255
