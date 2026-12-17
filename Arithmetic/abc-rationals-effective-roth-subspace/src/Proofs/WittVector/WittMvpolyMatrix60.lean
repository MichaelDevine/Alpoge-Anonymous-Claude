import Proofs.WittVector.WittNumberFieldPlace15
import Proofs.WittVector.WittMvpolyMatrix72
import Proofs.MvPolynomial.MvpolySubmodulePrime19
import Proofs.WittVector.WittMvpolyMatrix64

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittMatrixRingHomDef_11 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    aux_sym_3628 p (auxDef_4446 N q d × Fin d) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (l, x.2))
    (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x.1)

def wittRingHomSumDef_7 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ :
      AuxNs2444 N q d × Fin d => m)
    (a b) * aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (AuxNs2444.y b j, i)

def aux_sym_6866 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ :
        AuxNs2444 N q d × Fin d => m :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_sym_18, i)) ^ aux_sym_8498 N q d t *
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => m) (wittRingHomSumDef_7 p N q d m i a) P

def wittMatrixRingHomDef_9 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (aux_sym_1256.aux_sym_7932 p)) :=
  ((B f).map (σ i))⁻¹
end

def aux_sym_3206 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i : Fin d, X (AuxNs2444.aux_sym_18, i) ^ aux_sym_8498 N q d t * X (AuxNs2444.g, i) ^ auxDef_12147 N q d t)

def mvpolyPrimeAevalDef_16 (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1 :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i : Fin d, aeval ![X (AuxNs2444.a, i), X (AuxNs2444.aux_sym_135, i)] (h i))

def auxDef_12297 (N q d t : ℕ) : ℕ :=
  (aux_sym_8498 N q d t * (aux_sym_1682 N q d t + 1) + auxDef_9536 N q d t + auxDef_7243 N q t + auxDef_528 N q t + 4) ^ 4

def auxDef_7079 (N q d t u : ℕ) : ℕ := aux_sym_825 N q d t u / 2

def wittMatrixDetDef_7 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], aux_sym_825 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
      (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_4757 N q t + 1)
    (γ : ℝ), P ∈ submoduleDef_85 p _ _ 1 γ → γ ≤ auxDef_9536 N q d t →
    (∀ f j, ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N
        (wittMatrixRingHomDef_9 p N q d σ B i f)) P ∈
      submoduleDef_52 p _ _ (aux_sym_5845 {j}) (aux_sym_9521 N q t * aux_sym_8498 N q d t)) →
    ∃ R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1,
      R' ∈ submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t) ∧ R' ∈ submoduleDef_45 p _ _ (fun x => sumDef_113 N q d t c h' x.1)
          (aux_sym_4089 N q d t u h' 0 / d) ∧
      aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i a P - R' ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1)) * submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t)

def wittMatrixDetDef_10 : Prop :=
  auxDef_2951 → wittMatrixDetDef_5 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      aux_sym_825 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
      (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_4757 N q t + 1)
    (γ : ℝ), P ∈ submoduleDef_85 p _ _ 1 γ → γ ≤ auxDef_9536 N q d t →
    (∀ f j, ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t) N
        (wittMatrixRingHomDef_9 p N q d σ B i f)) P ∈
      submoduleDef_52 p _ _ (aux_sym_5845 {j}) (aux_sym_9521 N q t * aux_sym_8498 N q d t + 1)) →
    aux_sym_6866 p N q d t (aux_sym_4757 N q t + 1) i a P ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs2444.aux_decl_26, i)) ^ aux_sym_8498 N q d t} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_12297 N q d t)

def wittMvpolyMatrixDef_6 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], aux_sym_825 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    aux_sym_4775 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ auxDef_12147 N q d t) ∧
    aux_sym_3206 p N q d t * mvpolyPrimeAevalDef_16 p N q d t h ∈
      (wittMvpolySubmoduleDef_18 p N q d σ (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂)
          (sumDef_113 N q d t c h') (aux_sym_4089 N q d t u h') (auxDef_1114 N q d t u) 1 ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
          (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))) *
        submoduleDef_45 p _ _ 1 (auxDef_7079 N q d t u)

def wittMatrixRingHomDef_6 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (x : auxDef_4446 N q d) (i : Fin d), 1 ≤ aux_sym_825 N q d t u →
    aux_sym_2528 p (fun _ : AuxNs2444 N q d × Fin d => aux_sym_4757 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (map ((iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p (aux_sym_4757 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvpolyMatrixDef_12 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x))) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_4757 N q t + 1) (aux_sym_825 N q d t u)
        (wittMatrixRingHomDef_11 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_4757 N q t + 1))

def auxDef_13220 : Prop :=
  wittMatrixPrimeDef_5 → auxDef_2951 → wittMatrixDetDef_5 → wittMvpolySubmoduleDef_27 → wittMatrixRingHomDef_6 → wittMatrixDetDef_7 →
      wittMatrixDetDef_10 → wittMvpolyMatrixDef_6

def auxDef_13286 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (aux_sym_8498 N q d t + auxDef_12147 N q d t) : ℕ) +
        4 * (auxDef_985 N q d t u (d + 1) + auxDef_873 N q d t u (d + 1) + auxDef_12147 N q d t + 2) ≤ auxDef_7079 N q d t u ∧
      2 * auxDef_7079 N q d t u ≤ aux_sym_825 N q d t u

def auxDef_4435 : Prop := wittMvpolyMatrixDef_6 → mvpolyPrimeAevalDef_8 → auxDef_13286 → wittMatrixRingHomDef_6 → wittMatrixDetDef

end aux_sym_4781.AuxNs4098.AuxNs2724
