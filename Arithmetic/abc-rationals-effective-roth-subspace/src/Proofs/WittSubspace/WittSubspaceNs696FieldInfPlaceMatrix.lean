import Proofs.WittSubspace.WittSubspaceNs696FieldMvpolyPolyMatrix
import Proofs.WittSubspace.WittSubspaceNs696Kappa3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

def infPlaceMatrixSumDef {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := kappa9 N q t * ∑ i, c i + N * kappa8 N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure InfPlaceMatrixStruct (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_eq_hyp_2504 : InfinitePlace F
    → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace
        F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  prop_fld_1130 : ∀ b i, WittSubspaceNs70.logHeightFinrankDef_2 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  prop_fld_934 : ∀ ρ, WittSubspaceNs70.logHeightFinrankDef_2 (ε ρ) ≤ (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * J
  prop_fld_2284 : WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ 2 * kappa11 N q d t * J
  prop_fld_1220 : ∀ w i b, WittSubspaceNs70.logHeightFinrankDef_2 (ε (num w) * ∑ j, B (h_eq_hyp_2504 w) i j * y b j) ≤
    (2 * kappa11 N q d t + c w i + 1 / (2 * kappa13 N q d t)) * J
  prop_fld_1624 : ∀ w, WittSubspaceNs70.logHeightFinrankDef_2 (ε (num w) * θ) ≤ (3 * kappa11 N q d t - infPlaceMatrixSumDef q t (c w) + 1 / (2 * kappa13 N q d
      t)) * J
  val_fld_1152 : WittSubspaceNs70.logHeightFinrankDef_2 ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≤
    ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J
  core_arithmetic_ne_zero_lem_418 : (∑ ρ, ε ρ) ^ kappa13 N q d t * θ ≠ 0
  val_fld_740 : ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) -
      kappa9 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * kappa8 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)|

structure FinPlaceMatrixStruct6 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset
    (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F) (y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F) (M : ℤ) : Prop where
  val_fld_6148 : M ≠ 0
  prop_fld_1724 : Arithmetic2.artinGaloisDef M ≤ o
  core_arithmetic_ne_zero_lem_16 : ∀ g, u g ≠ 0
  prop_fld_1492 : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  sum_prod_mem_fld : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ sumDef_402 N q t g' = (M : 𝓞 F) ^ kappa15 N q t
  prop_fld_1522 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  prop_fld_346 : ∀ x, WittSubspaceNs70.logHeightFinrankDef_2 (y' x) ≤ kappa21 N q d t * J
  prop_fld_1764 : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (A g) ≤ kappa21 N q d t * J
  wittSubspaceDef_534 : kappa9 N q t * finPlaceIdealNormIdealDef_10 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) +
      1)) - 6 * d * N * kappa8 N q * J ≤
    ∑ g, (sumDef_402 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure WittSubspaceStruct162 (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (combinatoricsGraphDef_306
    : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  mvpoly_poly_matrix_exists_lem_12 : j₁ ≠ j₂
  core_arithmetic_le_lem_5736 : combinatoricsGraphDef_306 ≤ d
  val_fld_3598 : M₀ ≠ 0
  prop_fld_136 : Arithmetic2.artinGaloisDef M₀ ≤ o
  PrimeStruct136 : (M₀ : 𝓞 F) * mvpolyPolyDef_418 y j₁ = g * a
  mvpoly_poly_exists_of_finrank_lem_4 : (M₀ : 𝓞 F) * (mvpolyPolyDef_418 y j₂ + (combinatoricsGraphDef_306 : 𝓞 F) * mvpolyPolyDef_418 y j₁) = g * cc
  ncard_eq_lem_16 : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  prop_fld_1524 : g ≠ 0
  val_fld_62 : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  prop_fld_1350 : WittSubspaceNs70.logHeightFinrankDef_2 a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  prop_fld_624 : WittSubspaceNs70.logHeightFinrankDef_2 cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  prop_fld_1372 : WittSubspaceNs70.logHeightFinrankDef_2 g ≤ N * J
  prop_fld_478 : WittSubspaceNs70.logHeightFinrankDef_2 s₀ ≤ kappa21 N q d t * J
  prop_fld_842 : WittSubspaceNs70.logHeightFinrankDef_2 t₀ ≤ kappa21 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def IsInfPlaceFinrankLinIndepNeZeroPred (artinGaloisDef_324 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (h_eq_hyp_2504 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c
      w i) →
    (∀ w i b, w (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (artinGaloisDef_324 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), InfPlaceMatrixStruct N q d t B h_eq_hyp_2504 y c J
        num ε θ

def IsFinPlaceFinrankLinIndepExistsPred (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    idealNormIdealLogDef T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, WittSubspaceNs70.logHeightFinrankDef_2 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
    ∃ (sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F) (y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F) (M : ℤ),
      FinPlaceMatrixStruct6 N q d t B T a y ((cN N q d t u : ℝ) * finPlaceDiscrLogDef_2 B) J sumDef_606 y' A M

def IsFinrankLinIndepMatrixNeZeroPred (mvpoly_poly_eq_lem_1628 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, WittSubspaceNs70.logHeightFinrankDef_2 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (mvpoly_poly_eq_lem_1628 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
      1) < affineHeight ξ →
    ∃ (j₁ j₂ : Fin N) (combinatoricsGraphDef_306 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      WittSubspaceStruct162 N q d t u y ((mvpoly_poly_eq_lem_1628 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B) J j₁ j₂ combinatoricsGraphDef_306 M₀ a cc g s₀ t₀ h'

def IsWittSubspaceLePred154 : Prop :=
  ∀ (N q d t u : ℕ) (S E h_step_hyp_4812 h_step_hyp_59640 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N q -
        d) * J ≤ h_step_hyp_4812 →
    kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ h_step_hyp_59640 →
    h_step_hyp_4812 + h_step_hyp_59640 ≤ x →
    0 ≤ absDef_210 N q d t u 0 0 ∧ absDef_210 N q d t u 0 0 + 1 / (kappa22 N q d t u :
        ℝ) ≤ absDef_462 N q d t u 0 * (x / J)

def IsWittSubspaceLePred114 : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) -
      1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ absDef_210 N q d t u h' j ∧ absDef_210 N q d t u h' j + 1 / (kappa22 N q d t u :
          ℝ) ≤ absDef_462 N q d t u j * (x / J)

def kappa23 (artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (artinGaloisDef_324 N q d t u + cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u
      + 1)

def IsWittSubspaceEqPred1432 : Prop :=
  ∀ artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IsInfPlaceFinrankLinIndepNeZeroPred artinGaloisDef_324 → IsFinPlaceFinrankLinIndepExistsPred cN → IsFinrankLinIndepMatrixNeZeroPred mvpoly_poly_eq_lem_1628 → IsWittSubspaceLePred154 →
      IsWittSubspaceLePred114 →
    IsInfPlaceFinrankLogNeZeroPred → IsInfPlaceFinPlaceFinrankNeZeroPred4 (kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628)

def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20
      N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1

def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end ExplicitBounds.WittSubspaceNs696
