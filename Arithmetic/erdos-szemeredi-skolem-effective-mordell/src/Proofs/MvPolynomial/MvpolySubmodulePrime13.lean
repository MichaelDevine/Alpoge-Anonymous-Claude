module
public import Proofs.WittVector.WittNumberFieldMvpoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def submodulePrimeProdDef_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : aux_sym_3628 p (κ × Fin d) (AuxStruct4 K fun _ : ι × Fin d => m + 1)) (aux_sym_734 : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (AuxStruct4 K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, aux_sym_2528 p _ K (X (aux_sym_734 j, i))) ^ g j)

def auxDef_7034 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => auxDef_7034 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def mvpolyPrimeAevalDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k aux_sym_2730 aux_sym_6518 kY : ℕ)
    (r : aux_sym_3628 p (κ × Fin d) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι × Fin d => m + 1)) (aux_sym_734 : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι × Fin d => m + 1)
    (h_step_23110 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → aux_sym_734 j = cc ∧ g j = G (j + 1) ∧
      h_step_23110 + max (τ a) (τ cc) * auxDef_7034 d aux_sym_6518 G (j + 1) ≤ γ j) →
    kY + 4 * (auxDef_7034 d aux_sym_6518 G (d + 1) + G (d + 1) + aux_sym_6518 + 2) ≤ aux_sym_2730 → 2 * aux_sym_2730 ≤ k →
    (∀ i, aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : aux_sym_1256.aux_sym_7932 p)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ aux_sym_6518) →
    Y ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 kY →
    Y ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) (aux_sym_1256.aux_sym_7932 p) (fun x => τ x.1) h_step_23110 →
    Y * aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submodulePrimeProdDef_2 p (aux_sym_1256.aux_sym_7932 p) d m k r aux_sym_734 τ γ g 1 ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (m + 1) k r) *
        submoduleDef_45 p (fun _ : ι × Fin d => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 aux_sym_2730 →
    ∃ e : Fin d → ℕ, Y * aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i, X (cc, i) ^ e i) ∈
      submodulePrimeProdDef_2 p (aux_sym_1256.aux_sym_7932 p) d m k r aux_sym_734 τ γ g (d + 1)

end aux_sym_5167.AuxNs191.AuxNs380
