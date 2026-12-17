import Proofs.WittVector.WittMvpolyPrime6
import Proofs.WittVector.WittMvpolySubmodule6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleIInfDef wittSubmoduleDef_3 auxDef_10147 auxDef_7454 auxDef_11499 auxDef_2895 auxDef_79 aux_decl_644)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905 AuxNs2962 AuxNs1871 aux_sym_8158 auxDef_2477)
open aux_sym_5167.AuxNs477 (mvpolySumDef)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def mvpolyProdDef_8 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (AuxNs4792 r) K := ∏ j, X (AuxNs4792.aux_decl_365 j) ^ (ex r j - 1)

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
          submoduleDef_45 p (auxDef_994 r m) K 1 (4 * auxDef_2477 q r s l m κ : ℝ)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
