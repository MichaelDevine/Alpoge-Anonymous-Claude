import Proofs.WittVector.WittNumberFieldMvpoly52
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittMatrixRingHomDef_4 (m N : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* AuxStruct4 K fun _ : Fin N => m + 1) (aux_sym_2554 i j) * aux_sym_3790 p (fun _ :
      Fin N => m + 1) K j

def auxDef_7157 (m N : ℕ) (e : Fin N → ℕ) : aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * aux_sym_3790 p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def submoduleDef_93 (m N : ℕ) (s : ℝ) : Submodule K (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def wittMatrixPrimeDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (aux_sym_2554 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleDef_85 p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N (aux_sym_2554 f)) P₀ ∈
        submoduleDef_52 p (fun _ : Fin N => m + 1) K (aux_sym_5845 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4
            p K m N (aux_sym_2554 f)) P₀) ∈
          submoduleDef_93 p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def wittMatrixDetDef_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (aux_sym_2554 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : AuxStruct4 K fun _ : Fin N => m + 1) (σ : ℝ), aux_sym_2554.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K
        m N aux_sym_2554) P) ∈
      submoduleDef_93 p K m N σ →
    ∀ I : aux_sym_87 fun _ : Fin N => m + 1, aux_sym_377 p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e)
          (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P)) ∈
        submoduleDef_93 p K m N (σ - (m + 1) * (r₁ + 1) * c)

def wittMatrixDetDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : AuxStruct4 K fun _ : Fin N => m + 1) (δ c : ℝ), aux_sym_2554.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) P ∈ submoduleDef_52 p (fun _ : Fin N => m + 1) K
        (aux_sym_5845 {j}) δ) →
    ∀ I : aux_sym_87 fun _ : Fin N => m + 1, aux_sym_377 p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P) ∈
        submoduleDef_52 p (fun _ : Fin N => m + 1) K (aux_sym_5845 {j}) (δ - c)

end aux_sym_4781.AuxNs4098
