import Proofs.General.AuxLemmas178
import Foundations.MvPolynomial.MvpolyPolyEnnrealLe4
import Foundations.WittVector.WittMvpolyPoly11

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs306
open aux_sym_4249.AuxNs4096.aux_sym_9450

def ennrealNnrealSumDef (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun a => aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p i) a < l * T)
      + ∑ i : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun a => (l + c) * T < aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_3039 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_10634 p i0) a))
    < aux_sym_6310.aux_sym_127 (n := n) (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun _ => True)

def auxDef_6449 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ennrealNnrealSumDef n q (b + 1 + 2 * c') (aux_sym_8287 b l) l
def auxDef_9069 : Prop := ∀ n q b c' : ℕ, auxDef_6449 n q b c'

def wittMatrixPrimeDef_6 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, aux_sym_6310.AuxNs27 B' m (l * T) ((l + c) * T) T P

def auxDef_12046 : Prop := ∀ n q c m l : ℕ, ennrealNnrealSumDef n (q + 1) c m l → wittMatrixPrimeDef_6 n q c m l

def primeDef_40 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ aux_sym_5976 p K m r l T s

def auxDef_7841 : Prop := ∀ c m l : ℕ, wittMatrixPrimeDef_6 2 3 c m l → primeDef_40 (c + 2) m l

def mvpolyPrimeSumDef_6 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

def auxDef_11722 : Prop := ∀ S N₁ : ℕ, mvpolyPrimeSumDef_6 S N₁ (auxDef_827 S N₁)

def auxDef_3448 : Prop := ∀ s m l κ : ℕ, primeDef_40 s m l → mvpolyPrimeSumDef_6 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  aux_sym_349.auxDef_1961 (s + 1) l m κ

end aux_sym_5167.E.AuxNs306
