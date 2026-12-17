import Proofs.General.AuxLemmas1370
import Proofs.MvPolynomial.Mvpoly46

namespace aux_sym_5167.aux_sym_9444

def aux_decl_936 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def aux_sym_9927 (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def auxDef_3465 (s m l : ℕ) : ℕ := aux_decl_936 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def auxDef_9187 (l : ℕ) : ℕ := auxDef_3465 (E.AuxNs306.aux_sym_10311 + 2) (E.AuxNs306.auxDef_1065 l) l

end aux_sym_5167.aux_sym_9444

open MvPolynomial
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

def primeDef_144 (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], aux_sym_9927 d n M < p →
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : AuxStruct4 K (auxDef_2553 d n)), 0 < θ → Q ∈ submoduleDef_45 p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_9927 d n M) →
        Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0

def auxDef_2544 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ submoduleDef_45 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval z (Ξ l)) (aux_sym_5845 T) θ'

def mvpolyPrimeDef_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : AuxStruct4 K (auxDef_2553 r (m + 1))) (γ : ℝ), 1 ≤ N → aux_decl_936 r m N < p → Q ≠ 0 →
      Q ∈ submoduleDef_85 p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ aux_decl_936 r m N ∧
      aux_sym_2528 p _ K h ∈ aux_sym_7393 p (2 * (r * m) + 1 + r) Q

def AuxNs5078 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], mvpolyPrimeDef_5 p K

def primeDef_120 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ aux_sym_5976 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def AuxNs6107 : Prop := ∀ s m l : ℕ, 0 < s → primeDef_120 s m l →
    aux_sym_349.auxDef_1961 (s + 1) l m (auxDef_3465 s m l)

end aux_sym_5167.aux_sym_9444
