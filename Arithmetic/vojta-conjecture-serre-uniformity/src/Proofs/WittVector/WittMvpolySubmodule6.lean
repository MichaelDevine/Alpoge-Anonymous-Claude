module
public import Proofs.WittVector.WittMvpolyRingHom16
public import Proofs.WittVector.WittMvpolyPrime14
public import Proofs.MvPolynomial.MvpolyFinsetSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def auxDef_2477 (q r s l m κ : ℕ) : ℕ := aux_decl_644 1 q r s l m κ / 16

def wittMvpolyProdDef_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K) :=
  aux_sym_282 (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def AuxNs1224 : Prop := AuxNs3318 → AuxNs4905 → AuxNs989 → AuxNs1106 → AuxNs2962 → AuxNs4758 →
  mvpolySumDef →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ : ℕ),
    P ∈ wittSubmoduleIInfDef p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀ →
    ∃ aux_sym_3628 : AuxStruct4 K (auxDef_994 r m),
      auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P -
          auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 ∈
        submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) *
          submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_2477 q r s l m κ : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_2477 q r s l m κ : ℝ) ∧
      ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
        aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) K τ
          ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta)

def AuxNs3484 : Prop := AuxNs3318 → AuxNs4905 → AuxNs989 → AuxNs1106 → AuxNs4617 → mvpolySumDef →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ : ℕ),
    P ∈ wittSubmoduleIInfDef p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀ →
    ev K _ (auxDef_6697 p K r m) P ∈
      (Submodule.span K {aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m} ⊔
          submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
        submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_2477 q r s l m κ : ℝ)

def AuxNs2924 : Prop := AuxNs1871 → AuxNs1224 → AuxNs3484 → AuxNs4567 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p _ K h ∈ wittSubmoduleDef_3 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (aux_sym_3628 A : Fin n → AuxStruct4 K (auxDef_994 r m)),
      auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
            aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) -
          ∑ j, auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j ∈
        submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) *
          submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_2477 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 κ ∧ aux_sym_3628 j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_2477 q r s l m κ : ℝ) ∧
        (∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
          aux_sym_3628 j ∈ submoduleDef_45 p (auxDef_994 r m) K τ
            ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta)) ∧
        aux_sym_3628 j ∈ (Submodule.span K {auxDef_8307 p K r m AuxNs4792.lead ^ auxDef_11499 s l m} ⊔
            submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
          submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_2477 q r s l m κ : ℝ)

def primeDef_193 : Prop := AuxNs2924 → AuxNs1871 → AuxNs1224 → AuxNs3484 → AuxNs4567 → AuxNs6052 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : AuxNs3964 p (aux_sym_1256.aux_sym_7932 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (h i) ∈
        wittSubmoduleDef_3 p (aux_sym_1256.aux_sym_7932 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
    aux_sym_2528 p (auxDef_654 d r m) _ (mvpolyProdDef_7 (aux_sym_1256.aux_sym_7932 p) d r (auxDef_10147 q s l m) (auxDef_4798 d q s l m κ) h δ 0) ∈
      (wittMvpolySubmoduleDef_25 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r (auxDef_2895 q m)) τ (auxDef_13068 d q r s l m κ τ)
          (auxDef_4798 d q s l m κ) 1 ⊔
        submoduleDef_59 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r (auxDef_2895 q m))) *
      submoduleDef_45 p (auxDef_654 d r m) _ 1 ((aux_decl_644 d q r s l m κ / 2 : ℕ) : ℝ)

end aux_sym_5167.AuxNs477.aux_sym_9507
