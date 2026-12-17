import Proofs.MvPolynomial.MvpolyLogNnrealDefs4
import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.MvPolynomial.MvpolySubmodulePrime23

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_5167.E

variable [AuxNs32]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def auxDef_4726 (x : AuxStruct7 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + aux_sym_2158 k / k ≤ nnrealDef_175 x l ∧ (nnrealDef_175 x l : ℝ) ≤ τ l + aux_sym_2158 k / k + 3 / AuxNs32.sz k) ∧
  (∀ i : Fin s, γ i + 2 * aux_sym_2158 k ≤ auxDef_7742 x i)

open Classical in
def AuxNs4035 (x : AuxStruct7 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, auxDef_2407 k s (i + 1) (auxDef_7742 x i) + aux_sym_6769 k s (i + 1) * aux_sym_2158 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) ≤ aux_sym_6769 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def cardDef_119 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  k < AuxNs32.sz k ∧ ∀ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).AuxNs406

def cardSumDef_12 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (aux_sym_4405 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ aux_sym_4405 j f ∧ aux_sym_4405 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * aux_sym_4405 j f) →
    ∃ x : AuxStruct7 ι φ s k, auxDef_4726 x g τ γ ∧ AuxNs4035 x (fun i f => aux_sym_4405 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (AuxNs32.sz k : ℝ) ≤ aux_sym_4405 i f)

def primeCardProdDef_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    auxDef_4726 x g τ γ → (AuxNs32.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
    (m : ℝ) ≤ aux_sym_6769 k s (i + 1) * N → (∀ a, P a ∈ submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ i)) →
    ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s),
        R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
      (∏ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDef_41 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (fun l => (nnrealDef_227 κ x i l : ℝ))
                (auxDef_2407 k s (i + 1) (auxDef_7742 x i) * N)

def auxDef_1757 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : AuxStruct7 ι φ s k), 1 ≤ k →
  ∀ l, (listDef_82 ι κ φ n s k x).τ l ≤ 1

end aux_sym_5167.aux_sym_10514.AuxNs3032
