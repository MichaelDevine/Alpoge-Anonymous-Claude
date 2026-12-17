module
public import Proofs.WittVector.WittNumberFieldMvpoly21
public import Foundations.WittVector.WittMvpolyPoly3
public import Proofs.WittVector.WittMvpolySubmodule34

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def matrixDef_263 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def wittMatrixPrimeDef_2 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, aux_sym_6310.AuxNs27 B' m (l * T) ((l + c) * T) T P

def primeDef_120 (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ wittSubmoduleIInfDef p K m θ r l T s

def mvpolyPrimeDef_10 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

def auxDef_716 (q : ℕ) : ℕ := q + 4

def auxDef_7654 (q : ℕ) : ℕ := 3 * q + 16

def auxDef_8804 (q : ℕ) : ℕ := auxDef_716 q + 1 + 2 * auxDef_7654 q

def auxDef_10092 (q : ℕ) : ℕ := auxDef_8804 q + 3

def auxDef_9730 (q l : ℕ) : ℕ := 4 ^ ((l + auxDef_716 q + 1) / 2) - 1

def auxDef_9187 (q l : ℕ) : ℕ :=
  (fun N : ℕ => (N + 1) * N)^[2 * auxDef_9730 q l] (2 * (8 * (auxDef_9730 q l + 1) ^ 2 * (l + (auxDef_8804 q + 2))))

end aux_sym_5167.AuxNs477.AuxNs306
