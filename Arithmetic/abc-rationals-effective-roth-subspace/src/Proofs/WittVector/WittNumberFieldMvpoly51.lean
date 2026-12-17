import Proofs.General.LogSum4
import Proofs.NumberField.NumberFieldMvpolyFinrank128

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial _root_.NumberField aux_sym_5167

def wittMvpolySubmoduleDef_10 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (m k : ℕ)
    (ρ : auxDef_4446 N q d → MvPolynomial (AuxNs2444 N q d) R)
    (τ : AuxNs2444 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs2444 N q d × Fin d => m) :=
  null (ι := AuxNs2444 N q d × Fin d) (κ := auxDef_4446 N q d × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aux_sym_3790 p (fun _ : AuxNs2444 N q d × Fin d => m) (aux_sym_1256.aux_sym_7932 p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (auxDef_5413 j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def AuxNs2803 {N q d : ℕ} (z : AuxNs2444 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z AuxNs2444.aux_sym_18) * Algebra.norm ℤ (z AuxNs2444.g) * Algebra.norm ℤ (z AuxNs2444.aux_sym_135) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def mvpolyMatrixCardDef_9 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (AuxNs2444 N q d) ≤ aux_sym_1369 N q d t u ∧ Fintype.card (auxDef_4446 N q d) ≤ aux_sym_1369 N q d t u ∧
    d + 1 ≤ aux_sym_1369 N q d t u ∧ aux_sym_9827 N q t + 1 ≤ aux_sym_1369 N q d t u ∧ (∀ j ≤ d, auxDef_10505 N q d t u j ≤ aux_sym_1369 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q)
      (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (x : auxDef_4446 N q d),
      (mvpolyMatrixSumDef_3 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_2954 N q d t) (aux_sym_8122 N q t) (aux_sym_6686 N q t) x).totalDegree ≤ aux_sym_1369 N q d t u

end aux_sym_4781.AuxNs4098
