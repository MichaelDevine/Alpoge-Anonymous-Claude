module
public import Proofs.WittVector.WittMvpolySubmodule56

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def AuxNs4567 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (ρ j)) ∈ submoduleDef_98 p K r m k ρ

def AuxNs6052 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (i : Fin d),
    (submoduleDef_98 p K r m k (ρ i)).map (auxDef_2077 p K d r m i).toLinearMap ≤ submoduleDef_59 p K d r m k ρ ∧
    (∀ f : MvPolynomial (AuxNs4792 r) K,
      auxDef_2077 p K d r m i (aux_sym_2528 p (auxDef_994 r m) K f) = aux_sym_2528 p (auxDef_654 d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : AuxNs4792 r → ℝ) (x : ℝ) (Q : AuxStruct4 K (auxDef_994 r m)), Q ∈ submoduleDef_45 p (auxDef_994 r m) K τ x →
      auxDef_2077 p K d r m i Q ∈ submoduleDef_45 p (auxDef_654 d r m) K (fun y => τ y.1) x

def AuxNs629 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (AuxNs4792 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (AuxNs4792.aux_sym_1845, i) ^ δ i =
        aux_sym_4367 K d r h i * Q₁ + X (AuxNs4792.aux_sym_1845, i) ^ G * Q₂ + mvpolyDef_27 K d r c i * Q₃

def AuxNs4850 : Prop :=
  ∀ (K : Type) [Field K] (d r aux_sym_1474 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    mvpolyProdDef_7 K d r aux_sym_1474 E h δ d = ∏ i, X (AuxNs4792.aux_sym_1845, i) ^ finsetSumDef_119 d aux_sym_1474 E δ i

end aux_sym_5167.AuxNs477.aux_sym_9507
