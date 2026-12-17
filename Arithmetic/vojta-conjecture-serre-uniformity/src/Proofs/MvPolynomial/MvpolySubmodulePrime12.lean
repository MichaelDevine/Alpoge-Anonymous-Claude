import Proofs.WittVector.WittMvpolySubmodule27
import Proofs.NumberField.NumberFieldMvpolyPrime4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (wittSubmoduleDef_3 auxDef_10147 auxDef_2895 aux_decl_644 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs1871)

def aux_decl_887 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : AuxNs265 p) (θ : Fin n → AuxNs265 p) (s₀ n₀ M : AuxNs265 p)
    (τ : AuxNs4792 r → ℝ) : ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) :=
  wittMvpolySubmoduleDef_24 p (m + 1) k (mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 g₀ θ) s₀ n₀ M) (auxDef_11101 r) (auxDef_10827 q s l m κ) τ
    (auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))

def AuxNs1456 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (AuxNs4792 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X AuxNs4792.aux_sym_1845 ^ δ = aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h * Q₁ + X AuxNs4792.aux_sym_1845 ^ G * Q₂ +
        (X AuxNs4792.aux_sym_1180 * X AuxNs4792.aux_sym_1845 + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c) * Q₃

def primeDef_193 : Prop := AuxNs1871 → AuxNs1224 → AuxNs3484 → AuxNs4567 → AuxNs2924 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : AuxNs265 p) (θ : Fin q → AuxNs265 p) (s₀ n₀ M : AuxNs265 p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) h ∈ wittSubmoduleDef_3 p (aux_sym_1256.aux_sym_7932 p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
    aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) ∈
      (aux_decl_887 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleDef_98 p (aux_sym_1256.aux_sym_7932 p) r m k (wittMvpolyProdDef_2 p (aux_sym_1256.aux_sym_7932 p) r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
      submoduleDef_45 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) 1 ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ)

def AuxNs4280 : Prop := AuxNs4567 → AuxNs1456 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : AuxNs265 p) (θ : Fin q → AuxNs265 p) (s₀ n₀ M : AuxNs265 p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845) ^ auxDef_10827 q s l m κ 1} ⊔
        submoduleDef_98 p (aux_sym_1256.aux_sym_7932 p) r m k (wittMvpolyProdDef_2 p (aux_sym_1256.aux_sym_7932 p) r (auxDef_2895 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h)}) *
      submoduleDef_45 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) 1 ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ)

def AuxNs3159 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
      aux_sym_2528 p (auxDef_994 r m) K (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (aux_decl_644 1 q r s l m κ : ℝ) ∧
      aux_sym_2528 p (auxDef_994 r m) K (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈
        submoduleDef_45 p (auxDef_994 r m) K τ (auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r) 1)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
