module
public import Proofs.WittVector.WittMvpolyMatrix53

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def AuxNs3669 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (I : aux_sym_87 (auxDef_2553 2 (m + 1))),
    P ∈ wittSubmoduleIInfDef p K m θ r l T s → 2 * (m + 1) * aux_sym_377 p 1 I ≤ T → D p K I P ∈ wittSubmoduleIInfDef p K m θ r l T (s + 1)

def AuxNs1871 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))), P ∈ wittSubmoduleIInfDef p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : AuxStruct4 K (auxDef_2553 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ wittSubmoduleIInfDef p K m θ r l T s ∧ P₁ ∈ submoduleDef_85 p _ K 1 γ

def AuxNs6107 : Prop :=
  ∀ q s m l κ : ℕ, primeDef_120 q s m l → mvpolyPrimeDef_10 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    wittMvpolyPrimeDef_10 q (s + 1) l m κ

end aux_sym_5167.AuxNs477.AuxNs306
