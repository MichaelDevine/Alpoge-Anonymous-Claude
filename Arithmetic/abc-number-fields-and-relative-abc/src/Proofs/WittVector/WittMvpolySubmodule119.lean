import Proofs.NumberField.NumberFieldMvpolyFinrank129
import Proofs.WittVector.WittMvpolySubmodule99
import Proofs.NumberField.NumberFieldMvpolyPrime8
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe19

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

abbrev AuxNs4792 (r : ℕ) : Type := auxDef_13814 r

namespace AuxNs4792
variable {r : ℕ}
abbrev aux_sym_1845 : AuxNs4792 r := .inl 0
abbrev aux_decl_84 : AuxNs4792 r := .inl 1
abbrev beta : AuxNs4792 r := .inl 2
abbrev aux_sym_216 : AuxNs4792 r := .inl 3
abbrev zeta : AuxNs4792 r := .inl 4
abbrev auxDef_80 : AuxNs4792 r := .inl 5
abbrev aux_sym_5108 : AuxNs4792 r := .inl 6
abbrev lead : AuxNs4792 r := .inl 7
abbrev aux_sym_1180 : AuxNs4792 r := .inl 8
abbrev aux_sym_2686 : AuxNs4792 r := .inl 9
abbrev aux_decl_365 (j : Fin (r ^ 2 + 1)) : AuxNs4792 r := .inr j
end AuxNs4792

abbrev auxDef_994 (r m : ℕ) : AuxNs4792 r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def auxDef_7047 (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_3628 p (Fin 5) (AuxStruct4 K (auxDef_994 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) (ρ j)

def submoduleDef_98 (k : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    Submodule K (AuxStruct4 K (auxDef_994 r m)) :=
  aux_sym_8787 p K (m + 1) k (auxDef_7047 p K r m ρ)

def auxDef_8307 (y : AuxNs4792 r) : AuxStruct4 K (auxDef_994 r m) := aux_sym_2528 p (auxDef_994 r m) K (X y)

def auxDef_6697 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
  ![aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845, aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84]

def wittMvpolyProdDef_2 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K) :=
  mvpolyDef_215 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittMvpolyRingHomDef_2 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (auxDef_6697 p K r m) G

def wittFinsetProdDef {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C (θ w) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845)

end

def auxDef_3049 (q r : ℕ) (τ : AuxNs4792 r → ℝ) : ℝ :=
  max (τ AuxNs4792.aux_sym_1845) (max (τ AuxNs4792.aux_decl_84) ((r * τ AuxNs4792.beta + τ AuxNs4792.aux_sym_216) / q))

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleComapDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3 aux_decl_96 aux_sym_8158)

def AuxNs1138 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) (y : AuxNs4792 r)
    (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (N : ℕ), P ∈ wittSubmoduleComapDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * aux_sym_377 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (U.coeff j).vars) →
    ∃ R : AuxStruct4 K (auxDef_994 r m),
      ev K (auxDef_2553 2 (m + 1)) ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U]
          (D p K I P) =
        auxDef_8307 p K r m y ^ N * R

def AuxNs4758 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) (N : ℕ)
      (Q R : AuxStruct4 K (auxDef_994 r m))
    (ω : AuxNs4792 r → ℝ) (γ : ℝ), Q = auxDef_8307 p K r m y ^ N * R → Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ →
    R ∈ submoduleDef_45 p (auxDef_994 r m) K ω (γ - N * ω y)

def AuxNs4617 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → AuxNs4792 r) (N : Fin n → ℕ)
    (Q : AuxStruct4 K (auxDef_994 r m)), Function.Injective y → (∀ j, ∃ R, Q = auxDef_8307 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, auxDef_8307 p K r m (y j) ^ N j) * R

def AuxNs3459 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : AuxStruct4 K (auxDef_2553 2 (m + 1)))
    (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
    (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) (D' Λ Γ : ℝ),
    P ∈ submoduleDef_45 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w]) P -
        primeSumDef_3 p K m P x ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ) * D')

def AuxNs5554 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (AuxStruct4 K (auxDef_994 r m))),
    WittVector.truncate (m + 1) (wittFinsetProdDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
          wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def AuxNs989 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (AuxStruct4 K (auxDef_994 r m))) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittFinsetProdDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * auxDef_7047 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (auxDef_6697 p K r m) P -
        ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          primeSumDef_3 p K m P
            ![WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w]
            ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def AuxNs1106 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (E' : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) (N : ℕ), P ∈ wittSubmoduleComapDef p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (U.coeff j).vars) →
    ∃ R, primeSumDef_3 p K m P ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] E' =
        auxDef_8307 p K r m y ^ N * R

def AuxNs4567 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (ρ j)) ∈ submoduleDef_98 p K r m k ρ

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleIInfDef wittSubmoduleDef_3 auxDef_10147 auxDef_7454 auxDef_11499 auxDef_2895 auxDef_79 aux_decl_644)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905 AuxNs2962 AuxNs1871 aux_sym_8158 auxDef_2477)
open aux_sym_5167.AuxNs477 (mvpolySumDef)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def mvpolyProdDef_8 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (AuxNs4792 r) K :=
  ∏ j, X (AuxNs4792.aux_decl_365 j) ^ (ex r j - 1)

def AuxNs1224 : Prop := AuxNs3318 → AuxNs4905 → AuxNs989 → AuxNs1106 → AuxNs2962 →
    AuxNs4758 →
  mvpolySumDef →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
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

def AuxNs3484 : Prop := AuxNs3318 → AuxNs4905 → AuxNs989 → AuxNs1106 → AuxNs4617 →
    mvpolySumDef →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ : ℕ),
    P ∈ wittSubmoduleIInfDef p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀ →
    ev K _ (auxDef_6697 p K r m) P ∈
      (Submodule.span K {aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m} ⊔
          submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
        submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_2477 q r s l m κ : ℝ)

def AuxNs2924 : Prop := AuxNs1871 → AuxNs1224 → AuxNs3484 → AuxNs4567 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p _ K h ∈ wittSubmoduleDef_3 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (aux_sym_3628 A : Fin n → AuxStruct4 K (auxDef_994 r m)),
      auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
            aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) -
          ∑ j, auxDef_8307 p K r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j ∈
        submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) *
          submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_2477 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 κ ∧
          aux_sym_3628 j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_2477 q r s l m κ : ℝ) ∧
        (∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
          aux_sym_3628 j ∈ submoduleDef_45 p (auxDef_994 r m) K τ
            ((auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ
                AuxNs4792.beta)) ∧
        aux_sym_3628 j ∈ (Submodule.span K {auxDef_8307 p K r m AuxNs4792.lead ^ auxDef_11499 s l m} ⊔
            submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
          submoduleDef_45 p (auxDef_994 r m) K 1 (4 * auxDef_2477 q r s l m κ : ℝ)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (wittSubmoduleDef_3 auxDef_10147 auxDef_2895 aux_decl_644 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs1871)

def aux_decl_887 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : AuxNs265 p) (θ : Fin n → AuxNs265 p)
    (s₀ n₀ M : AuxNs265 p)
    (τ : AuxNs4792 r → ℝ) : ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)) :=
  wittMvpolySubmoduleDef_24 p (m + 1) k (mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 g₀ θ) s₀ n₀ M) (auxDef_11101 r)
      (auxDef_10827 q s l m κ) τ
    (auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))

def AuxNs1456 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (AuxNs4792 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X AuxNs4792.aux_sym_1845 ^ δ = aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h * Q₁ + X
          AuxNs4792.aux_sym_1845 ^ G * Q₂ +
        (X AuxNs4792.aux_sym_1180 * X AuxNs4792.aux_sym_1845 + X AuxNs4792.aux_sym_2686 * X AuxNs4792.aux_decl_84 - C c) * Q₃

def primeDef_193 : Prop := AuxNs1871 → AuxNs1224 → AuxNs3484 → AuxNs4567 → AuxNs2924 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : AuxNs265 p) (θ : Fin q → AuxNs265 p) (s₀ n₀ M : AuxNs265 p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) h ∈ wittSubmoduleDef_3 p (aux_sym_1256.aux_sym_7932 p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
    aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval
            ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) ∈
      (aux_decl_887 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleDef_98 p (aux_sym_1256.aux_sym_7932 p) r m k
            (wittMvpolyProdDef_2 p (aux_sym_1256.aux_sym_7932 p) r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
      submoduleDef_45 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) 1 ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ)

def AuxNs4280 : Prop := AuxNs4567 → AuxNs1456 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → aux_decl_644 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : AuxNs265 p) (θ : Fin q → AuxNs265 p) (s₀ n₀ M : AuxNs265 p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p)
          (X AuxNs4792.aux_sym_1845) ^ auxDef_10827 q s l m κ 1} ⊔
        submoduleDef_98 p (aux_sym_1256.aux_sym_7932 p) r m k
            (wittMvpolyProdDef_2 p (aux_sym_1256.aux_sym_7932 p) r (auxDef_2895 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p)
              (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h)}) *
      submoduleDef_45 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) 1 ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ)

def AuxNs3159 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
      aux_sym_2528 p (auxDef_994 r m) K (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈ submoduleDef_45 p (auxDef_994 r m) K 1
              (aux_decl_644 1 q r s l m κ : ℝ) ∧
      aux_sym_2528 p (auxDef_994 r m) K (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)) ∈
        submoduleDef_45 p (auxDef_994 r m) K τ (auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r) 1)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 auxDef_2895 aux_decl_644 auxDef_4798 auxDef_9390 auxDef_12073 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs1871)

theorem aux_lem_12296 (h_step_37681 : AuxNs1871) (h_step_39765 : AuxNs1224) (h_step_33449 : AuxNs3484) (h_step_22260 : AuxNs4567)
    (h_step_17529 : AuxNs2924) (h_step_41544 : primeDef_193) (h_step_49823 : AuxNs1456) (h_step_49494 : AuxNs4280)
    (h_step_28045 : AuxNs3159) : primeCoeffDef_5 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) := by
    unfold auxDef_4798 auxDef_9390; positivity
  have hSB : aux_decl_644 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ
          (1 + 1)) := rfl
  have aux_sym_4352 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ auxDef_4798 1 q s l m κ (1 + 1) := by
      unfold auxDef_4798 auxDef_9390
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, aux_sym_8602, hhom, hδ, hmem⟩ := hC p (aux_sym_1256.aux_sym_7932 p) θ (r ^ 2) hθ aux_sym_4352 hκ
  refine ⟨auxDef_10147 q s l m + δ, ?_⟩
  have h_step_3248 : 2 * (aux_decl_644 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_step_41544 h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_17529 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_step_49494 h_step_22260 h_step_49823 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ aux_sym_8602 hhom hδ
  obtain ⟨h2, h3⟩ := h_step_28045 q s l m κ r hq hr p (aux_sym_1256.aux_sym_7932 p) δ hδ τ hτ
  have key := aux_sym_5167.A.mem_of_submodule_lem_39 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_1256.aux_sym_7932 p))
      (mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))
    (U := fun j _ => aux_sym_2528 p _ _ (X (auxDef_11101 r j)) ^ auxDef_10827 q s l m κ j)
    (F := fun j => if j = 0 then
      aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p)
              (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h)
      else aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)))
    (d := 1) le_rfl h_step_3248 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨aux_sym_5167.A.aux_le_lem_3137 (by exact_mod_cast hk) h2, h3⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507

end
