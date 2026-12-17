import Proofs.WittVector.WittNumberFieldPlace19
import Proofs.WittVector.WittMvpolyMatrix72
import Proofs.MvPolynomial.MvpolySubmodulePrime19
import Proofs.WittVector.WittMvpolyMatrix70
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittMatrixRingHomDef_12 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    aux_sym_3628 p (auxDef_11688 N q d (aux_decl_916 N t) × Fin d) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (l, x.2))
    (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x.1)

def wittRingHomSumDef_5 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916
      N t) × Fin d => m)
    (a b) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b j, i)

def wittDef_20 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => m) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N
        t) × Fin d => m :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_sym_18, i)) ^ aux_decl_672 N q d t *
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => m) (wittRingHomSumDef_5 p N q d t m i a) P

def auxDef_11288 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (aux_sym_1256.aux_sym_7932 p)) :=
  ((B f).map (σ i))⁻¹
end

def primeProdDef_2 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1 :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i : Fin d, X (AuxNs4022.aux_sym_18, i) ^ aux_decl_672 N q d t * X (AuxNs4022.g, i) ^ aux_decl_701 N q
          d t)

def mvpolyPrimeAevalDef_7 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (aux_sym_1256.aux_sym_7932 p)) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1 :=
  aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i : Fin d, aeval ![X (AuxNs4022.a, i), X (AuxNs4022.aux_sym_135, i)] (h i))

def auxDef_13912 (N q d t : ℕ) : ℕ :=
  (aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + aux_decl_847 N q t + aux_decl_917 N q t + 4) ^ 4

def auxDef_2492 (N q d t u : ℕ) : ℕ := aux_decl_965 N q d t u / 2

def wittMatrixDetDef_11 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], aux_decl_965 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ :
      Fin N => aux_sym_10064 N q t + 1)
    (γ : ℝ), P ∈ submoduleDef_85 p _ _ 1 γ → γ ≤ aux_decl_663 N q d t →
    (∀ f j, ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i
        f)) P ∈
      submoduleDef_52 p _ _ (aux_sym_5845 {j}) (aux_sym_9521 N q t * aux_decl_672 N q d t)) →
    ∃ R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1,
      R' ∈ submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t) ∧ R' ∈ submoduleDef_45 p _ _ (fun x => sumDef_52 N q d t c h' x.1) (aux_sym_3734 N
          q d t u h' 0 / d) ∧
      wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a P - R' ∈
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t)

def wittMatrixDetDef_6 : Prop :=
  wittMatrixDetDef_9 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], aux_decl_965 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ :
      Fin N => aux_sym_10064 N q t + 1)
    (γ : ℝ), P ∈ submoduleDef_85 p _ _ 1 γ → γ ≤ aux_decl_663 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ aux_decl_916 N t) →
      ev (aux_sym_1256.aux_sym_7932 p) _ (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N e)
          (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i
              f)) P) ∈
        submoduleDef_93 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N ((aux_sym_9521 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - aux_decl_901 N q) *
            aux_decl_672 N q d t +
          (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1))) →
    wittDef_20 p N q d t (aux_sym_10064 N q t + 1) i a P ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4022.aux_decl_26, i)) ^ aux_decl_672 N q d t} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) * submoduleDef_45 p _ _ 1 (auxDef_13912 N q d t)

def wittMvpolyMatrixDef : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], aux_decl_965 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N),
    aux_sym_4775 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ aux_decl_701 N q d t) ∧
    primeProdDef_2 p N q d t * mvpolyPrimeAevalDef_7 p N q d t h ∈
      (wittMvpolySubmoduleDef_30 p N q d (aux_decl_916 N t) σ (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775
          j₁ j₂)
          (sumDef_52 N q d t c h') (aux_sym_3734 N q d t u h') (auxDef_11008 N q d t u) 1 ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
          (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))) *
        submoduleDef_45 p _ _ 1 (auxDef_2492 N q d t u)

def wittMatrixRingHomDef_16 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (x : auxDef_11688 N q d (aux_decl_916 N t)) (i : Fin d), 1 ≤ aux_decl_965 N q d t u →
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (map ((iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p (aux_sym_10064 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x))) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))

def auxDef_3760 : Prop :=
  wittMatrixPrimeDef_7 → wittMatrixDetDef_9 → wittMatrixDetDef_5 → wittMvpolySubmoduleDef_27 → wittMatrixRingHomDef_16
      → wittMatrixDetDef_11 → wittMatrixDetDef_6 →
      wittMvpolyMatrixDef

def auxDef_7574 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (aux_decl_672 N q d t + aux_decl_701 N q d t) : ℕ) +
        4 * (aux_decl_731 N q d t u (d + 1) + aux_decl_1010 N q d t u (d + 1) + aux_decl_701 N q d t + 2) ≤ auxDef_2492 N q d t u ∧
      2 * auxDef_2492 N q d t u ≤ aux_decl_965 N q d t u

def auxDef_11204 : Prop := wittMvpolyMatrixDef → mvpolyPrimeAevalDef_8 → auxDef_7574 → wittMatrixRingHomDef_16 → wittMatrixDetDef_12

end aux_sym_4781.AuxNs4098
