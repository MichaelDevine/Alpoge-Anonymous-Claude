import Proofs.WittVector.WittMvpolySubmodule28

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleComapDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3 aux_decl_96 aux_sym_8158)

def AuxNs1138 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (N : ℕ), P ∈ wittSubmoduleComapDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * aux_sym_377 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (U.coeff j).vars) →
    ∃ R : AuxStruct4 K (auxDef_994 r m),
      ev K (auxDef_2553 2 (m + 1)) ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] (D p K I P) =
        auxDef_8307 p K r m y ^ N * R

def AuxNs4758 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : AuxNs4792 r) (N : ℕ) (Q R : AuxStruct4 K (auxDef_994 r m))
    (ω : AuxNs4792 r → ℝ) (γ : ℝ), Q = auxDef_8307 p K r m y ^ N * R → Q ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ →
    R ∈ submoduleDef_45 p (auxDef_994 r m) K ω (γ - N * ω y)

def AuxNs4617 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → AuxNs4792 r) (N : Fin n → ℕ)
    (Q : AuxStruct4 K (auxDef_994 r m)), Function.Injective y → (∀ j, ∃ R, Q = auxDef_8307 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, auxDef_8307 p K r m (y j) ^ N j) * R

def AuxNs3459 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
    (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) (D' Λ Γ : ℝ),
    P ∈ submoduleDef_45 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w]) P -
        primeSumDef_3 p K m P x ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ) * D')

def AuxNs5554 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (AuxStruct4 K (auxDef_994 r m))),
    WittVector.truncate (m + 1) (wittFinsetProdDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) +
          wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def AuxNs989 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (AuxStruct4 K (auxDef_994 r m))) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittFinsetProdDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * auxDef_7047 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w).coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (auxDef_6697 p K r m) P -
        ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          primeSumDef_3 p K m P
            ![WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w]
            ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def AuxNs1106 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (y : AuxNs4792 r) (L U : WittVector p (AuxStruct4 K (auxDef_994 r m)))
    (E' : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) (N : ℕ), P ∈ wittSubmoduleComapDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_994 r m)) ∉ (U.coeff j).vars) →
    ∃ R, primeSumDef_3 p K m P ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_994 r m) K y ^ e * U] E' = auxDef_8307 p K r m y ^ N * R

def AuxNs4567 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (ρ j)) ∈ submoduleDef_98 p K r m k ρ

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
