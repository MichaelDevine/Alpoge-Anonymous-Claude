module
public import Proofs.General.LogSum
public import Proofs.NumberField.NumberFieldMvpolyFinrank62

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167

def wittMvpolySubmoduleDef_10 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (m k : ℕ) (ρ : auxDef_4446 N q d → MvPolynomial (AuxNs2444 N q d) R)
    (τ : AuxNs2444 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => m) :=
  null (ι := AuxNs2444 N q d × Fin d) (κ := auxDef_4446 N q d × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (auxDef_5413 j, i))) ^ g j)

def wittMatrixDetDef_3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], aux_sym_1369 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    aux_sym_4775 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p)
            (∏ i, X (AuxNs2444.aux_sym_18, i) ^ aux_sym_826 N q d t * X (AuxNs2444.g, i) ^ auxDef_842 N q d t * X (AuxNs2444.aux_sym_135, i) ^ ex i) ∈
      wittMvpolySubmoduleDef_10 p N q d σ (aux_sym_9827 N q t + 1) (aux_sym_1369 N q d t u)
        (mvpolyMatrixSumDef_3 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_2954 N q d t) (aux_sym_8122 N q t) (aux_sym_6686 N q t)) (sumDef_63 N q d t c h') (aux_sym_6627 N q d t u h')
        (auxDef_10505 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def AuxNs2803 {N q d : ℕ} (z : AuxNs2444 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z AuxNs2444.aux_sym_18) * Algebra.norm ℤ (z AuxNs2444.g) * Algebra.norm ℤ (z AuxNs2444.aux_sym_135) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixNormCoeffStruct2 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ)
    (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : AuxNs2444 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvpolyMatrixSumDef_3 (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_2954 N q d t) (aux_sym_8122 N q t) (aux_sym_6686 N q t) x) = 0
  coeff : ∀ x a, aux_sym_349.aux_sym_2211 ((mvpolyMatrixSumDef_3 (𝓞 F) B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_2954 N q d t) (aux_sym_8122 N q t) (aux_sym_6686 N q t) x).coeff a) ≤ o
  size : ∀ l, aux_sym_349.aux_sym_2211 (z l) ≤ sumDef_63 N q d t c h' l * J
  weight : ∀ l, sumDef_63 N q d t c h' l ≤ aux_sym_1369 N q d t u
  aux_sym_3044 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  aux_sym_9365 : aux_sym_4775 ≤ d
  aux_sym_9316 : j₁ ≠ j₂
  aux_sym_734 : ∀ j ≤ d, aux_sym_17 (Algebra.norm ℤ (z (auxDef_5413 j))) ≤ (aux_sym_1369 N q d t u : ℝ) * J ∧ 0 ≤ aux_sym_6627 N q d t u h' j ∧
    aux_sym_6627 N q d t u h' j + 1 / (aux_sym_1369 N q d t u : ℝ) ≤ auxDef_10505 N q d t u j * (aux_sym_17 (Algebra.norm ℤ (z (auxDef_5413 j))) / J)
  ne : AuxNs2803 z B M M₀ ≠ 0
  small : aux_sym_17 (AuxNs2803 z B M M₀) ≤ (aux_sym_1369 N q d t u : ℝ) * J
end Field

def numberFieldPlaceMatrixDef_6 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_step_14247 : InfinitePlace F → Fin q) (aux_sym_5389 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * aux_sym_4586 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < aux_decl_372 ξ →
    ∃ (z : AuxNs2444 N q d → 𝓞 F) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixNormCoeffStruct2 N q d t u B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ c' h' ((cF N q d t u : ℝ) * aux_sym_4586 T B) J z

def mvpolyMatrixCardDef_9 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (AuxNs2444 N q d) ≤ aux_sym_1369 N q d t u ∧ Fintype.card (auxDef_4446 N q d) ≤ aux_sym_1369 N q d t u ∧
    d + 1 ≤ aux_sym_1369 N q d t u ∧ aux_sym_9827 N q t + 1 ≤ aux_sym_1369 N q d t u ∧ (∀ j ≤ d, auxDef_10505 N q d t u j ≤ aux_sym_1369 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ)
      (j₁ j₂ : Fin N) (x : auxDef_4446 N q d),
      (mvpolyMatrixSumDef_3 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_2954 N q d t) (aux_sym_8122 N q t) (aux_sym_6686 N q t) x).totalDegree ≤ aux_sym_1369 N q d t u

def numberFieldPlaceMatrixDef_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ aux_sym_4586 T B

end aux_sym_5167.AuxNs191.AuxNs380
