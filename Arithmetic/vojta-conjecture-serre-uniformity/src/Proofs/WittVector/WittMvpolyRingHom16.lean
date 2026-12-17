module
public import Proofs.WittVector.WittMvpolySubmodule56

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def aux_sym_8158 (p : ℕ) {ι : Type} (dep : ι → ℕ) : aux_sym_384 dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def wittMvpolyRingHomDef_2 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (auxDef_6697 p K r m) G

def wittFinsetProdDef {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C (θ w) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845)

end

def primeSumDef_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (x e : aux_sym_3628 p (Fin 2) S) : S :=
  ∑ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
    ev K (auxDef_2553 2 (m + 1)) x (D p K I P) * ev K (auxDef_2553 2 (m + 1)) e (monomial I 1)

def AuxNs1871 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N : ℕ), P ∈ wittSubmoduleIInfDef p K m θ R l T s →
    weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N P ∈ wittSubmoduleIInfDef p K m θ R l T s

def AuxNs3589 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : aux_sym_3628 p ι S) (c : S) (N : ℕ) (P : AuxStruct4 K dep), P.IsWeightedHomogeneous (aux_sym_8158 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def AuxNs3318 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (AuxStruct4 K dep)), ∃ w : WittVector p (AuxStruct4 K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : aux_sym_384 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def AuxNs4905 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDef_45 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ submoduleDef_45 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : AuxStruct4 K dep) (lam : ℝ), 0 ≤ lam → c ∈ submoduleDef_45 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* AuxStruct4 K dep) c).coeff j ∈ submoduleDef_45 p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aux_sym_3790 p dep K l).coeff j ∈ submoduleDef_45 p dep K ω (ω l * p ^ j / p ^ m)

def AuxNs3940 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : aux_sym_3628 p (Fin n) (AuxStruct4 K dep)) (Λ D' : ℝ) (Q : AuxStruct4 K (auxDef_2553 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ submoduleDef_45 p _ K 1 D' →
    ev K (auxDef_2553 n (m + 1)) x Q ∈ submoduleDef_45 p dep K ω (Λ * D')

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

def AuxNs2962 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (x e : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ submoduleDef_45 p _ K 1 D' → primeSumDef_3 p K m P x e ∈ submoduleDef_45 p dep K ω (Λ * D')

end aux_sym_5167.AuxNs477.aux_sym_9507
