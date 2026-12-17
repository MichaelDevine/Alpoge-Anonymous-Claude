import Proofs.NumberField.NumberFieldComputableCard2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def aux_sym_5464 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def auxDef_10321 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + auxDef_10321 l (8 * (2 * M + 1) ^ 2)

def aux_sym_5025 (d n M : ℕ) : ℕ := auxDef_10321 (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def mvpolyEvalSumDef_2 (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, AuxNs296 k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, AuxNs296 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        aux_sym_17 (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (aux_sym_17 (eval z (u j f)) / J))

def mvpolyPrimeAevalDef_2 (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) τ γ
        (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def submoduleComapDef_4 : AuxNs4792 ι V → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .t z T θ => (submoduleComapDef dep _ (wittDef_21 p _ (y z)) (aux_sym_5845 T) (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype
  | .c ω γ => (submoduleDef_41 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

def aux_sym_5434 : aux_sym_7815 (AuxNs4792 ι V) → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .atom a => submoduleComapDef_4 p dep N y a
  | .sup x x' => aux_sym_5434 x ⊓ aux_sym_5434 x'
  | .inf x x' => aux_sym_5434 x ⊔ aux_sym_5434 x'
end

end aux_sym_5167.aux_sym_10514
