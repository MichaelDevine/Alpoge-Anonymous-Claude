import Proofs.WittVector.WittNumberFieldPlace19
import Proofs.NumberField.NumberFieldPlaceMatrix46
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167

def sumDef_24 {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := aux_sym_9521 N q t * ∑ i, c i + N * aux_decl_901 N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure PlaceMatrixNormStruct (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_14247 : InfinitePlace F
    → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace
        F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  fld_1445 : ∀ b i, aux_sym_349.aux_sym_2211 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  fld_1202 : ∀ ρ, aux_sym_349.aux_sym_2211 (ε ρ) ≤ (2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * J
  fld_2848 : aux_sym_349.aux_sym_2211 θ ≤ 2 * aux_sym_5748 N q d t * J
  sum_fld_5 : ∀ w i b, aux_sym_349.aux_sym_2211 (ε (num w) * ∑ j, B (h_step_14247 w) i j * y b j) ≤
    (2 * aux_sym_5748 N q d t + c w i + 1 / (2 * aux_sym_9509 N q d t)) * J
  fld_2060 : ∀ w, aux_sym_349.aux_sym_2211 (ε (num w) * θ) ≤ (3 * aux_sym_5748 N q d t - sumDef_24 q t (c w) + 1 / (2 * aux_sym_9509 N q d
      t)) * J
  sum_fld_3 : aux_sym_349.aux_sym_2211 ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) ≤
    ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t) * J
  aux_sym_5824 : (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ ≠ 0
  fld_345 : ((d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + aux_sym_5748 N q d t) -
      aux_sym_9521 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * aux_decl_901 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ) : ℝ)|

structure PlaceMatrixNormStruct4 (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset
    (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F) (y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F) (M : ℤ) : Prop where
  fld_2721 : M ≠ 0
  fld_2186 : aux_sym_5167.aux_sym_17 M ≤ o
  aux_sym_436 : ∀ g, u g ≠ 0
  sum_fld_7 : ∀ g i b, (M : 𝓞 F) ^ aux_decl_916 N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  finset_sum_fld : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ sumDef_151 N q t g' = (M : 𝓞 F) ^ aux_decl_847 N q t
  fld_1924 : ∀ g, aux_sym_349.aux_sym_2211 (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  fld_455 : ∀ x, aux_sym_349.aux_sym_2211 (y' x) ≤ aux_sym_10538 N q d t * J
  fld_2227 : ∀ g, aux_sym_349.aux_sym_2211 (A g) ≤ aux_sym_10538 N q d t * J
  aux_sym_5421 : aux_sym_9521 N q t * placeIdealLogDef_5 T a - aux_sym_9521 N q t * d * J / (4 * ((t : ℝ) +
      1)) - 6 * d * N * aux_decl_901 N q * J ≤
    ∑ g, (sumDef_151 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure NormLogStruct2 (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (aux_sym_4775
    : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  aux_sym_9316 : j₁ ≠ j₂
  aux_sym_9365 : aux_sym_4775 ≤ d
  fld_1589 : M₀ ≠ 0
  fld_147 : aux_sym_5167.aux_sym_17 M₀ ≤ o
  aux_sym_9384 : (M₀ : 𝓞 F) * aux_sym_3289 y j₁ = g * a
  aux_sym_8888 : (M₀ : 𝓞 F) * (aux_sym_3289 y j₂ + (aux_sym_4775 : 𝓞 F) * aux_sym_3289 y j₁) = g * cc
  aux_sym_4609 : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  fld_1928 : g ≠ 0
  fld_27 : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  fld_1715 : aux_sym_349.aux_sym_2211 a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  fld_836 : aux_sym_349.aux_sym_2211 cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  fld_1745 : aux_sym_349.aux_sym_2211 g ≤ N * J
  fld_651 : aux_sym_349.aux_sym_2211 s₀ ≤ aux_sym_10538 N q d t * J
  fld_1106 : aux_sym_349.aux_sym_2211 t₀ ≤ aux_sym_10538 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def numberFieldPlaceMatrixDef_8 (aux_sym_2016 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (h_step_14247 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c
      w i) →
    (∀ w i b, w (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (aux_sym_2016 N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), PlaceMatrixNormStruct N q d t B h_step_14247 y c J
        num ε θ

def numberFieldPlaceMatrixDef_27 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (aux_sym_5389 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, sumDef_149 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    placeIdealLogDef_2 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, aux_sym_349.aux_sym_2211 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
    ∃ (aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F) (y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F) (M : ℤ),
      PlaceMatrixNormStruct4 N q d t B T a y ((cN N q d t u : ℝ) * matrixLogDef_2 B) J aux_sym_10153 y' A M

def numberFieldMatrixFinrankDef_5 (aux_sym_6792 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, aux_sym_349.aux_sym_2211 (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (aux_sym_6792 N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
      1) < aux_decl_372 ξ →
    ∃ (j₁ j₂ : Fin N) (aux_sym_4775 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      NormLogStruct2 N q d t u y ((aux_sym_6792 N q d t u : ℝ) * matrixLogDef_2 B) J j₁ j₂ aux_sym_4775 M₀ a cc g s₀ t₀ h'

def auxDef_10190 : Prop :=
  ∀ (N q d t u : ℕ) (S E h_step_4222 h_step_52782 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + aux_sym_5748 N q d t) - aux_sym_9521 N q t * S - d * N * aux_decl_901 N q -
        d) * J ≤ h_step_4222 →
    aux_sym_9521 N q t * E - aux_sym_9521 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * aux_decl_901 N q * J ≤ h_step_52782 →
    h_step_4222 + h_step_52782 ≤ x →
    0 ≤ aux_sym_3734 N q d t u 0 0 ∧ aux_sym_3734 N q d t u 0 0 + 1 / (aux_decl_965 N q d t u :
        ℝ) ≤ auxDef_11008 N q d t u 0 * (x / J)

def auxDef_7298 : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) -
      1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ aux_sym_3734 N q d t u h' j ∧ aux_sym_3734 N q d t u h' j + 1 / (aux_decl_965 N q d t u :
          ℝ) ≤ auxDef_11008 N q d t u j * (x / J)

def aux_decl_848 (aux_sym_2016 cN aux_sym_6792 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (aux_decl_847 N q t + aux_decl_916 N t + aux_sym_9509 N q d t * d + d + 4) * (aux_sym_2016 N q d t u + cN N q d t u + aux_sym_6792 N q d t u
      + 1)

def auxDef_12828 : Prop :=
  ∀ aux_sym_2016 cN aux_sym_6792 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, numberFieldPlaceMatrixDef_8 aux_sym_2016 → numberFieldPlaceMatrixDef_27 cN → numberFieldMatrixFinrankDef_5 aux_sym_6792 → auxDef_10190 →
      auxDef_7298 →
    numberFieldPlaceFinrankDef_25 → numberFieldPlaceMatrixDef_4 (aux_decl_848 aux_sym_2016 cN aux_sym_6792)

def aux_decl_636 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def aux_decl_705 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (aux_sym_9509 N q d t + 1) * aux_decl_636 N d

def aux_decl_594 (N q d t _u : ℕ) : ℕ :=
  aux_sym_1329 d * (2 + aux_decl_917 N q t * d + (d + 2) * aux_decl_847 N q t * aux_decl_917 N q t + aux_decl_847 N q t * aux_decl_917
      N q t * d +
    aux_decl_917 N q t + aux_decl_916 N t * aux_decl_917 N q t * d + aux_decl_916 N t * d) + N + 1

def aux_decl_693 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end aux_sym_4781.AuxNs4098
