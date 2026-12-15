module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def WittSubspaceNs184 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def WittSubspaceNs720 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def WittSubspaceNs348 : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def WittSubspaceNs140 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      artinGaloisDef (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def FinPlaceIdealNormIdealStruct4 : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def IsInfPlaceFinrankLogExistsPred2 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * discrLogAbsDef_6 F

def IsFinPlaceFinrankLogExistsPred4 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), discrLogAbsDef_6 F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ logHeightFinrankDef_2 n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * discrLogAbsDef_6 F

def IsIdealNormIdealFinrankExistsPred2 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → discrLogAbsDef_6 F ≤ H → logHeightFinrankDef_2 L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ logHeightFinrankDef_2 U ≤ K * H ∧ logHeightFinrankDef_2 M ≤ K * discrLogAbsDef_6 F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      artinGaloisDef (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        artinGaloisDef (Algebra.norm ℤ U) + K * discrLogAbsDef_6 F

def IsIdealFinrankSumExistsPred : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → discrLogAbsDef_6 F ≤ H → logHeightFinrankDef_2 L₀ ≤ H →
    (∀ f, logHeightFinrankDef_2 (L f) ≤ H) → logHeightFinrankDef_2 x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, logHeightFinrankDef_2 (g f) ≤ K * H) ∧ logHeightFinrankDef_2 μ ≤ K * H

def InfPlaceFinrankStruct : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), discrLogAbsDef_6 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ logHeightFinrankDef_2 (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ logHeightFinrankDef_2 (w f i) ≤ ν) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * discrLogAbsDef_6 F

def WittSubspaceNs1208 : Prop := FinrankLogSumStruct → FinPlaceIdealNormIdealStruct4
def WittSubspaceNs1004 : Prop := WittSubspaceNs124 → FinPlaceIdealNormIdealStruct4 → IsInfPlaceFinrankLogExistsPred2
def WittSubspaceNs588 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 → FinPlaceIdealNormIdealStruct4 → WittSubspaceNs140 → IsFinPlaceFinrankLogExistsPred4
def IsWittSubspaceEqPred810 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 → IsIdealNormIdealFinrankExistsPred2
def CombinatoricsGraphNs614 : Prop := InfPlaceFinrankLogStruct4 → IsFinrankExistsPred36 → IsIdealFinrankSumExistsPred
def WittSubspaceNs892 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 → WittSubspaceNs720 → IsInfPlaceFinrankLogExistsPred2 → InfPlaceFinrankStruct
def WittSubspaceNs636 : Prop := InfPlaceFinrankLogStruct4 → FinrankLogSumStruct → WittSubspaceNs720 → WittSubspaceNs184 → WittSubspaceNs348 →
  IsFinPlaceFinrankLogExistsPred4 → IsIdealNormIdealFinrankExistsPred2 → IsIdealFinrankSumExistsPred → InfPlaceFinrankStruct → WittSubspaceNs50

theorem witt_subspace_prop_lem_80 (product : WittSubspaceNs184) (absNorm : WittSubspaceNs348) (submoduleDef_246 : WittSubspaceNs140)
    (matrixDef_584 : WittSubspaceNs720) (ideal : WittSubspaceNs1208) (sized : WittSubspaceNs1004)
    (coprime : WittSubspaceNs588) (quotient : IsWittSubspaceEqPred810) (reduce : CombinatoricsGraphNs614)
    (infinite : WittSubspaceNs892) (parts : WittSubspaceNs636) : IsWittSubspaceEqPred1332 := fun witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 residue denominator =>
  parts witt_subspace_eq_of_mvpoly_poly_lem_350 denominator matrixDef_584 product absNorm (coprime witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 (ideal denominator) submoduleDef_246)
    (quotient witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48) (reduce witt_subspace_eq_of_mvpoly_poly_lem_350 residue)
    (infinite witt_subspace_eq_of_mvpoly_poly_lem_350 finrank_lt_lem_48 matrixDef_584 (sized finrank_lt_lem_48 (ideal denominator)))

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
