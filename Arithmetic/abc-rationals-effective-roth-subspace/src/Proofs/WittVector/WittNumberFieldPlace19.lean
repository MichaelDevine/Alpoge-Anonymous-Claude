import Proofs.General.LogSum3
import Proofs.NumberField.NumberFieldPlaceMatrix44
import Proofs.NumberField.NumberFieldMvpolyFinrank128
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial _root_.NumberField aux_sym_5167

def mvpolyMatrixDef_10 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d
    → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) : auxDef_11688 N q d (aux_decl_916 N t) → MvPolynomial (AuxNs4022 N q d (aux_decl_916
        N t)) R :=
  mvpolyMatrixSumDef_11 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_9509 N q d t) (sumDef_151 N q t) (aux_decl_847 N q t)

def wittMvpolySubmoduleDef_30 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (m k : ℕ)
    (ρ : auxDef_11688 N q d r₁ → MvPolynomial (AuxNs4022 N q d r₁) R) (τ : AuxNs4022 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d r₁ × Fin d => m) :=
  null (ι := AuxNs4022 N q d r₁ × Fin d) (κ := auxDef_11688 N q d r₁ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aux_sym_3790 p (fun _ : AuxNs4022 N q d r₁ × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (auxDef_3843 j, i))) ^ g j)

def wittMatrixDetDef_12 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], aux_decl_965 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    aux_sym_4775 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p)
            (∏ i, X (AuxNs4022.aux_sym_18, i) ^ aux_decl_672 N q d t * X (AuxNs4022.g, i) ^ aux_decl_701 N q d t * X (AuxNs4022.aux_sym_135, i) ^ ex
                i) ∈
      wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂) (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def matrixDetNormDef {N q d r₁ : ℕ} (z : AuxNs4022 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z AuxNs4022.aux_sym_18) * Algebra.norm ℤ (z AuxNs4022.g) * Algebra.norm ℤ (z AuxNs4022.aux_sym_135) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixNormCoeffStruct3 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin q) (M
    M₀ : ℤ)
    (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : AuxNs4022 N q d (aux_decl_916 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (mvpolyMatrixDef_10 N q d t (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x) = 0
  coeff : ∀ x a, aux_sym_349.aux_sym_2211 ((mvpolyMatrixDef_10 N q d t (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, aux_sym_349.aux_sym_2211 (z l) ≤ sumDef_52 N q d t c h' l * J
  weight : ∀ l, sumDef_52 N q d t c h' l ≤ aux_decl_965 N q d t u
  aux_sym_3044 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  aux_sym_9365 : aux_sym_4775 ≤ d
  aux_sym_9316 : j₁ ≠ j₂
  aux_sym_734 : ∀ j ≤ d, aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (auxDef_3843 j))) ≤ (aux_decl_965 N q d t u :
          ℝ) * J ∧ 0 ≤ aux_sym_3734 N q d t u h' j ∧
    aux_sym_3734 N q d t u h' j + 1 / (aux_decl_965 N q d t u : ℝ) ≤ auxDef_11008 N q d t u j * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ
        (z (auxDef_3843 j))) / J)
  ne : matrixDetNormDef z B M M₀ ≠ 0
  small : aux_sym_5167.aux_sym_17 (matrixDetNormDef z B M M₀) ≤ (aux_decl_965 N q d t u : ℝ) * J
end Field

def numberFieldPlaceMatrixDef_4 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_step_14247 : InfinitePlace F → Fin q) (aux_sym_5389 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, sumDef_149 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    placeIdealLogDef_2 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < aux_decl_372 ξ →
    ∃ (z : AuxNs4022 N q d (aux_decl_916 N t) → 𝓞 F) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixNormCoeffStruct3 N q d t u B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * matrixLogDef_2 B) J z

def mvpolyMatrixCardDef_5 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (AuxNs4022 N q d (aux_decl_916 N t)) ≤ aux_decl_965 N q d t u ∧ Fintype.card (auxDef_11688 N q d (aux_decl_916 N
        t)) ≤ aux_decl_965 N q d t u ∧
    d + 1 ≤ aux_decl_965 N q d t u ∧ aux_sym_10064 N q t + 1 ≤ aux_decl_965 N q d t u ∧ (∀ j ≤ d, auxDef_11008 N q d t u j ≤ aux_decl_965 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ :
        ℤ) (aux_sym_4775 : ℕ)
      (j₁ j₂ : Fin N) (x : auxDef_11688 N q d (aux_decl_916 N t)),
      (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x).totalDegree ≤ aux_decl_965 N q d t u

def numberFieldMatrixLogDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ matrixLogDef_2 B

end aux_sym_4781.AuxNs4098
