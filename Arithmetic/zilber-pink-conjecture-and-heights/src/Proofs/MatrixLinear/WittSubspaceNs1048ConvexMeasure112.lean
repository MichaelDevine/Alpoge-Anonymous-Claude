module
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def convexMeasureDef_112 (dep : ι → ℕ) : ConvexMeasureNs106 dep → ℕ := fun β => β.1.2 + 1

def matrixLinearDef_1512 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def affineHeight (a : CombinatoricsGraphNs4 dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def IsSubmoduleAbsLePred6 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | matrixLinearDef_1512 p ω a ≤ γ}
def IsSubmoduleAbsLtPred8 (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | matrixLinearDef_1512 p ω a < γ}
def IsSubmodulePrimeAbsLePred (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoreArithmeticNs16 K dep) := restrictSupport K {a | γ ≤ matrixLinearDef_1512 p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : CombinatoricsGraphNs4 dep →₀ E) (ε : ArtinGaloisNs1088 p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure MatrixLinearCommNs (t : CombinatoricsGraphNs4 dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : ArtinGaloisNs1088 p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def abs_exists_lem_108 (t : CombinatoricsGraphNs4 dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (absDef_436 p I) ∧ x = t I}

variable (p K) in
def IsSubmoduleEqPred6 (D : ℕ) (t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E) (s : CombinatoricsGraphNs4 dep) : Submodule K E :=
  abs_exists_lem_108 p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure ConvexMeasureConeNs4 [Fintype ι] (π : ∀ N : ℝ, CoreArithmeticNs16 K dep →ₗ[K] SubmoduleStruct50 p dep K N) (e : (ι → ℤ) → CoreArithmeticNs16 K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = IsSubmodulePrimeAbsLePred p dep K 1 N
  supp_coeff_eq_zero_of_mvpoly_poly_lem : ∀ z, constantCoeff (e z) = 1
  prop_fld_2186 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((IsSubmoduleAbsLePred6 p dep K (wittSubspaceDef_564 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (submoduleDef_36 dep K (wittDef_82 p K z) (wittSubspaceDef_564 T) θ)
  log_eventually_lem_8 : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (IsSubmodulePrimeAbsLePred p dep K τ γ).map (π N) = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E) (e : (ι → ℤ) → CoreArithmeticNs16 K dep)
    (ϱ : CoreArithmeticNs16 K dep →ₐ[K] E) (ν : ConvexMeasureNs106 dep → E) : Prop where
  convex_measure_eq_zero_lem_1016 : ∀ β, ν β ∈ IsSubmoduleEqPred6 p K D t (Finsupp.single β 1)
  lead : ∀ a : CombinatoricsGraphNs4 dep, ∀ L : List (ConvexMeasureNs106 dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : CombinatoricsGraphNs4 dep | (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a) ∧ affineHeight p a < affineHeight p s}, IsSubmoduleEqPred6 p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ abs_exists_lem_108 p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (wittDef_82 p K fun β : ConvexMeasureNs106 dep => z β.1.1) * J ∈
      abs_exists_lem_108 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : ConvexMeasureNs106 dep, ∃ J ∈ abs_exists_lem_108 p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (wittDef_82 p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
