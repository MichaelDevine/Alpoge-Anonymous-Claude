module
public import Proofs.ArtinGalois.WittSubspaceNs1056MatrixLinear134

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def primeDef_202 (p : ℕ) {ι : Type} (dep : ι → ℕ) : ConvexMeasureNs106 dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def wittWittMvpolyDef_4 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (wittMvpolyPolyDef_36 p K r m) G

def wittWittDef {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef - WittVector.map C (θ w) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472)

end

def primeDef_86 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (x e : ArtinGaloisNs1088 p (Fin 2) S) : S :=
  ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
    ev K (primeDef_54 2 (m + 1)) x (D p K I P) * ev K (primeDef_54 2 (m + 1)) e (monomial I 1)

def WittSubspaceNs294 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N : ℕ), P ∈ IsWittSubmoduleWittLePred2 p K m θ R l T s →
    weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) N P ∈ IsWittSubmoduleWittLePred2 p K m θ R l T s

def WittSubspaceNs600 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p ι S) (c : S) (N : ℕ) (P : CoreArithmeticNs16 K dep), P.IsWeightedHomogeneous (primeDef_202 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def PolynomialRingsNs1116 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (CoreArithmeticNs16 K dep)), ∃ w : WittVector p (CoreArithmeticNs16 K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : ConvexMeasureNs106 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def WittSubspaceNs864 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : CoreArithmeticNs16 K dep) (lam : ℝ), 0 ≤ lam → c ∈ IsSubmoduleAbsLePred p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c).coeff j ∈ IsSubmoduleAbsLePred p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (threeSiteGhzOrWittVar p dep K l).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (ω l * p ^ j / p ^ m)

def MatrixLinearNs1596 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : ArtinGaloisNs1088 p (Fin n) (CoreArithmeticNs16 K dep)) (Λ D' : ℝ) (Q : CoreArithmeticNs16 K (primeDef_54 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ IsSubmoduleAbsLePred p _ K 1 D' →
    ev K (primeDef_54 n (m + 1)) x Q ∈ IsSubmoduleAbsLePred p dep K ω (Λ * D')

def WittSubspaceNs170 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (N : ℕ), P ∈ wittSubmoduleWittDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * deg_ne_lem p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (U.coeff j).vars) →
    ∃ R : CoreArithmeticNs16 K (matrixLinearDef_134 r m),
      ev K (primeDef_54 2 (m + 1)) ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] (D p K I P) =
        mvpolyPolyDef_868 p K r m y ^ N * R

def PolynomialRingsNs1606 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) (N : ℕ) (Q R : CoreArithmeticNs16 K (matrixLinearDef_134 r m))
    (ω : CoreArithmeticNs2806 r → ℝ) (γ : ℝ), Q = mvpolyPolyDef_868 p K r m y ^ N * R → Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ →
    R ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (γ - N * ω y)

def WittSubspaceNs798 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → CoreArithmeticNs2806 r) (N : Fin n → ℕ)
    (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)), Function.Injective y → (∀ j, ∃ R, Q = mvpolyPolyDef_868 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, mvpolyPolyDef_868 p K r m (y j) ^ N j) * R

def WittSubspaceNs572 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (D' Λ Γ : ℝ),
    P ∈ IsSubmoduleAbsLePred p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w]) P -
        primeDef_86 p K m P x ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ) * D')

def WittSubspaceNs976 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))),
    WittVector.truncate (m + 1) (wittWittDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
          wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def WittSubspaceNs154 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittWittDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (wittMvpolyPolyDef_36 p K r m) P -
        ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          primeDef_86 p K m P
            ![WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w]
            ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def WittSubspaceNs164 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (E' : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (N : ℕ), P ∈ wittSubmoduleWittDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (U.coeff j).vars) →
    ∃ R, primeDef_86 p K m P ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] E' = mvpolyPolyDef_868 p K r m y ^ N * R

def MatrixLinearNs1148 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (x e : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ IsSubmoduleAbsLePred p _ K 1 D' → primeDef_86 p K m P x e ∈ IsSubmoduleAbsLePred p dep K ω (Λ * D')

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
