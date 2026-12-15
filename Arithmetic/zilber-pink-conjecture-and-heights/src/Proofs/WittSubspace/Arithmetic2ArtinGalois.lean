module
public import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456Part2
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def artinGaloisDef (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive CoreArithmeticNs2806 (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace CoreArithmeticNs2806
variable {ι V : Type}
def ConvexMeasureSitesNs2 (k : ℕ) : CoreArithmeticNs2806 ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def ArtinGaloisNs846 (A : Set V) : CoreArithmeticNs2806 ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end CoreArithmeticNs2806

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def submoduleAbsDef_8 : CoreArithmeticNs2806 ι V → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
  | .t z T θ => poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ N (submoduleDef_36 dep _ (wittDef_82 p _ (y z)) (wittSubspaceDef_564 T) (θ * N))
  | .c ω γ => poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ N (IsSubmoduleAbsLtPred2 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def IsConvexMeasureLePred102 (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : ℝ :=
  finrankSubmoduleDef_6 (x.eval (submoduleAbsDef_8 p dep N y)) (x'.eval (submoduleAbsDef_8 p dep N y)) / Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
end

structure ArtinGaloisNs2550 (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)
structure WittSubspaceNs74 (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (ArtinGaloisNs2550 ι V)
def WittSubspaceNs74.S {ι V : Type} (r : WittSubspaceNs74 ι V) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) := .atom (.t r.z r.T r.θ)
def WittSubspaceNs74.K {ι V : Type} (o : V) (r : WittSubspaceNs74 ι V) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) :=
  .coreArithmeticDef_30 (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure WittSubspaceNs848 : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (WittSubspaceNs74 ι V)
attribute [instance] WittSubspaceNs848.fin WittSubspaceNs848.dec
namespace WittSubspaceNs848
variable (T : WittSubspaceNs848)
structure MatrixLinearNs126 : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => MatrixLinearNs1650.ConvexMeasureNs1770.absDef_456 (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) ∧ (r.K T.o).CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 T.k ∧ a.ArtinGaloisNs846 T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def IsPrimeLePred104 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * IsConvexMeasureLePred102 p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (IsConvexMeasureLePred102 p T.dep N y r.S f.P + IsConvexMeasureLePred102 p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, artinGaloisDef (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * artinGaloisDef (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  norm_lt_of_prime_lem : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ artinGaloisDef (y r.z f.ϖ) ∧
          2 * artinGaloisDef (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def MatrixLinearNs622 (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.IsPrimeLePred104 p N y fun v l => artinGaloisDef (y v l) / J
end WittSubspaceNs848
def IsWittSubspaceExistsPred10 : Prop := ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → ∃ J₀ Q : ℕ, T.MatrixLinearNs622 J₀ Q
def IsSubmodulePrimeComputableExistsPred : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → T.MatrixLinearNs622 (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def submoduleAbsDef_20 (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) : Submodule K (CoreArithmeticNs16 K fun _ : ι => n) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 1 ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) :
    ℕ → Submodule K (CoreArithmeticNs16 K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ IsSubmoduleAbsLePred p _ K 1 k ⊓ IsSubmoduleAbsLePred p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k r ⊔ null r τ γ U j) * IsSubmoduleAbsLePred p _ K 1 k
end
def ArtinGaloisNs60 {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * artinGaloisDef (F.coeff a) ≤ J

def PolynomialRingsNs32 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, ArtinGaloisNs60 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, ArtinGaloisNs60 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        artinGaloisDef (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (artinGaloisDef (eval z (u j f)) / J)) →
    M ≠ 0 → artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) τ γ
        (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F = 0

open NumberField in
def MvpolyPolyDiscrStruct4 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic2
