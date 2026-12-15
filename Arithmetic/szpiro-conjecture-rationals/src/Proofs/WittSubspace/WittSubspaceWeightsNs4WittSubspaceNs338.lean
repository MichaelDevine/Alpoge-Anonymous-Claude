module
public import Proofs.CoreArithmetic.CoreCoreArithmeticEq
public import Proofs.WittSubspace.WittSubspaceWeightsNs4SubmodulePred8
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4GaloisStruct26

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core

abbrev WittSubspaceNs338 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def WittSubspaceNs338.mvpolyPolyIdealDef_196 (f : WittSubspaceNs338 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def WittSubspaceNs338.expDef_4 (f : WittSubspaceNs338 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def WittSubspaceNs338.sumDef_144 (l c W : ℕ) (f : WittSubspaceNs338 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.mvpolyPolyIdealDef_196 = 0 then 0 else min (l + c + ∑ i, (f.mvpolyPolyIdealDef_196 i).natAbs) W) else W

abbrev wittSubspaceDef_950 (γ Φ B : Type) (s A : ℕ) :=
  WittSubspaceNs1056 γ (Fin s ⊕ WittSubspaceNs338 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (WittSubspaceNs338 B s A)

def IsWittSubspaceEqPred1530 (𝓜 : ArtinGaloisNs80 γ s Φ B) (l c W D₀ : ℕ) (𝒜 : wittSubspaceDef_950 γ Φ B s A) : Prop :=
  let core_arithmetic_eq_lem_22754 := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ WittSubspaceNs338 B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.schemes_curves_eq_lem_2522 f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map core_arithmetic_eq_lem_22754 ∧ (∀ f, 𝒜.witt_subspace_eq_lem_2366 f none = Polynomial.X ∧ 𝒜.mvpolyPolyDef_720 f none = 0) ∧
  (∀ f i, 𝒜.witt_subspace_eq_lem_2366 f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map core_arithmetic_eq_lem_22754 ∧ 𝒜.mvpolyPolyDef_720 f (some i) = (𝓜.el (𝓜.fr f.1 i)).map core_arithmetic_eq_lem_22754) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ WittSubspaceNs338 B s A × Bool → S) (Θ : S),
    let D := mvpolyPolyDef_454 κ x 𝒜.D
    let dl := mvpolyPolyDef_454 κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * zmodDef_250 κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ zmodDef_250 κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.mvpolyPolyIdealDef_196 i + f.expDef_4)).toNat * zmodDef_250 κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.sumDef_144 l c W * zmodDef_250 κ x Θ (𝒜.be f) = D * el (𝓜.absDef_232 f.1) ^ l ∧
      zmodDef_250 κ x 0 (𝒜.submoduleDef_176 f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.mvpolyPolyIdealDef_196 i).toNat * zmodDef_250 κ x Ξ (𝒜.submoduleDef_176 f (some i)) = D * u ^ (-f.mvpolyPolyIdealDef_196 i).toNat * Ξ

def WittSubspaceStruct74 : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (artin_galois_mem_lem_526 : WittSubspaceNs338 B s A),
  ∃ 𝒜 : wittSubspaceDef_950 γ Φ B s A, 𝒜.inf = artin_galois_mem_lem_526 ∧ IsWittSubspaceEqPred1530 𝓜 l c W D₀ 𝒜

def WittPrimeNatDegStruct2 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.MatrixLinearNs622 c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : WittSubspaceNs1086 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.val_exists_lem β = M.gen (𝓜.absDef_232 β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (mvpolyPolyDef_454 c T 𝓜.dl) → zmodDef_250 c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, mvpolyPolyDef_454 c T 𝓜.dl * χ (M.gen f) = zmodDef_250 c T Θ (𝓜.el f)

def WittSubspaceNs872 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : wittSubspaceDef_950 γ Φ B s A), IsWittSubspaceEqPred1530 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.MatrixLinearNs622 κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => 2 ^ l + 1)
        (R : WittSubspaceNs338 B s A → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.PolynomialRingsNs232 κ p (2 ^ l + 1) f Q₀ (R f)

def IsPrimeEqPred106 : Prop := WittPrimeNatDegStruct2 → (∀ (p : ℕ) [Fact p.Prime], IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p)) → WittSubspaceNs872

def PolynomialRingsNs2050 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : ArtinGaloisNs80 γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, artinGaloisDef (κ g) ≤ J) → 𝓜.MatrixLinearNs622 κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mvpolyPolyDef_454 κ t 𝓜.dl ≠ 0 →
    zmodDef_250 κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ artinGaloisDef v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def CoreArithmeticNs3694 : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ CoreArithmeticNs966 δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (absDef_232 : B → Φ) (w : Nat.Primes → CoreArithmeticInjNs2 L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + CoreArithmeticNs966 ≤ A → v ≠ 0 → E ≠ 0 → artinGaloisDef v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ArtinGaloisNs1938 (w q) (x (fr (β q) i)))) →
  ∃ (a : WittSubspaceNs338 B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → WittSubspaceNs338 B s A)
    (artin_galois_mem_lem_526 : WittSubspaceNs338 B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : WittSubspaceNs338 B s A => x (absDef_232 f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.sumDef_144 l c W)
    let All := fun (f : WittSubspaceNs338 B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.mvpolyPolyIdealDef_196 i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All artin_galois_mem_lem_526 (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (matrix_linear_eventually_lem_124 (w q) q (x (absDef_232 (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (absDef_232 βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (artinGaloisDef E + δ ^ 2) ≤
      (∑ q ∈ Ps, (matrix_linear_eventually_lem_124 (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (CoreArithmeticNs966 : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b artin_galois_mem_lem_526)‖

def PadicValAbsStruct : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |matrix_linear_eventually_lem_124 w q y| ≤ padicValInt q v

def PadicValValStruct2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → matrix_linear_eventually_lem_124 w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → matrix_linear_eventually_lem_124 w q (y * y') = matrix_linear_eventually_lem_124 w q y + matrix_linear_eventually_lem_124 w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ matrix_linear_eventually_lem_124 w q y) ∧ (w.valuation L y = 1 ↔ matrix_linear_eventually_lem_124 w q y = 0)

def IsAbsExistsPred134 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def PadicValLogPrimeStruct4 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrix_linear_eq_lem_6312 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = artinGaloisDef v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * artinGaloisDef v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = matrix_linear_eq_lem_6312 q

def IsPadicValLogPrimeNeZeroPred4 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ artinGaloisDef v / A + artinGaloisDef E + δ ^ 2

def LogHeightExpNormStruct : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def IsWittSubspaceEqPred504 : Prop := IsAbsExistsPred134 → LogHeightExpNormStruct

def IsWittSubspaceEqPred786 : Prop := GaloisStruct26 → PadicValAbsStruct → PadicValValStruct2 → IsAbsExistsPred134 → PadicValLogPrimeStruct4 → IsPadicValLogPrimeNeZeroPred4 → LogHeightExpNormStruct → CoreArithmeticNs3694

def IsWittSubspaceEqPred118 : Prop := WittSubspaceStruct74 → WittSubspaceNs872 → PolynomialRingsNs2050 → CoreArithmeticNs3694 → PadicValLogPrimeStruct4 → IsLogHeightNatDegExistsPred2 → IsLogHeightSeparableExistsPred

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
