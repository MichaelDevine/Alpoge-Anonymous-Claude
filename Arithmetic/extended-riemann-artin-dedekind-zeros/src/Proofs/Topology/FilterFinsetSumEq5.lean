module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
import Proofs.Finset.FinsetCardSumEq24

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem sum_eq_lem_510 {ι : Type} [Fintype ι] [DecidableEq ι] (B : AuxNs2966 g → ι → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => ∑ i, B s i) = ∑ i : AuxNs2966 g → ι, aux_decl_423 fun s => B s (i s) :=
  aux_sym_9507.sum_eq_lem_510 B
theorem sum_prod_le_lem_9 (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (x) : |(aux_decl_423 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  aux_sym_9507.sum_prod_le_lem_9 B x
theorem sum_le_lem_450 {P : Type} (F : AuxStruct18 P) (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (Φ : AuxNs4045 g → P) :
    F.val (aux_sym_2072 (aux_decl_423 B) (Φ ∘ auxDef_172)) ≤ ∑ s, F.val (aux_sym_2072 (B s) (Φ ∘ auxDef_7949 s)) :=
  aux_sym_9507.sum_le_lem_450 F B Φ

variable (L : Fin 3 → (aux_sym_7379 → Q) → ℚ)

theorem sum_prod_eq_lem_30 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    aux_decl_1013 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * aux_sym_5108 L k τ M z :=
  aux_sym_9507.sum_prod_eq_lem_30 L τ hμ z
theorem aux_eq_lem_8920 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : aux_sym_7379 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : aux_sym_5108 L k τ M z = aux_sym_5108 L k τ M z' :=
  aux_sym_9507.aux_eq_lem_8920 L τ M h

theorem aux_decl_412 {e b : ℝ} (h : AuxStruct11 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (aux_sym_340 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * aux_sym_9569 j (aux_sym_51 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ aux_sym_4773 g k j A A',
          (aux_decl_529 (X := fun _ _ => Fin k → Q) (fun i => aux_sym_55 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  aux_sym_9507.aux_decl_412 h g k j A A' θ

theorem aux_eq_lem_7179 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : aux_sym_340 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : aux_sym_340 a → Fin n → Q,
      aux_sym_9569 n (aux_sym_51 a Q) x = aux_sym_9569 j (aux_sym_51 (a * h) (Fin k → Q)) fun e => r e (x (aux_decl_670 e)) :=
  aux_sym_9507.aux_eq_lem_7179 hn

end AuxNs1051

end aux_sym_4249
