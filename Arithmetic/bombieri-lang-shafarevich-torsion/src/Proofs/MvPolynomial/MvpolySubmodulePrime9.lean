module
public import Proofs.WittVector.WittMvpolyPrime14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def AuxNs5599 : Prop := AuxNs4567 → AuxNs6052 → AuxNs629 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → aux_decl_644 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : AuxNs3964 p (aux_sym_1256.aux_sym_7932 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    aux_sym_2528 p (auxDef_654 d r m) _ (mvpolyProdDef_7 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {(∏ i, aux_sym_2528 p (auxDef_654 d r m) (aux_sym_1256.aux_sym_7932 p) (X (AuxNs4792.aux_sym_1845, i))) ^ auxDef_4798 d q s l m κ (j + 1)} ⊔
        submoduleDef_59 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r (auxDef_2895 q m)) ⊔
        Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p (auxDef_654 d r m) _ (mvpolyProdDef_7 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ j)}) *
      submoduleDef_45 p (auxDef_654 d r m) _ 1 ((aux_decl_644 d q r s l m κ / 2 : ℕ) : ℝ)

def AuxNs854 : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      aux_sym_2528 p (auxDef_654 d r m) K (mvpolyProdDef_7 K d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ j) ∈
              submoduleDef_45 p (auxDef_654 d r m) K 1 (aux_decl_644 d q r s l m κ : ℝ) ∧
        aux_sym_2528 p (auxDef_654 d r m) K (mvpolyProdDef_7 K d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ j) ∈
          submoduleDef_45 p (auxDef_654 d r m) K (fun x => τ x.1) (auxDef_13068 d q r s l m κ τ j)

end aux_sym_5167.AuxNs477.aux_sym_9507
