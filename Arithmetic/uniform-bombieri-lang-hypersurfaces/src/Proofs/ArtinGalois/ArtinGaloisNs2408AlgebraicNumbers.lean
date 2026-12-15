import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace ArtinGaloisNs2408
abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

def MatrixLinearNs2246 {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure IsSumExistsPred8 (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] where
  S : IntermediateField AlgebraicNumbers Ω
  K : IntermediateField AlgebraicNumbers Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  prop_fld_846 : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  mvpoly_poly_ideal_eq_zero_lem_10 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation AlgebraicNumbers Ω Ω) (i : ι),
    AlgebraicIndependent AlgebraicNumbers y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin AlgebraicNumbers (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure ConvexMeasureNs412 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (H : IsSumExistsPred8 Ω) where
  f : AlgebraicNumbers[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def derivDef_12 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (f : AlgebraicNumbers[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def IsArtinGaloisNePred18 (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def CoreArithmeticNs818 {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → AlgebraicNumbers) : Prop :=
  ∃ P : MvPolynomial ι AlgebraicNumbers, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def abelian_heights_le_lem_94 (f : AlgebraicNumbers[X]) (x : AlgebraicNumbers) (n : ℕ) : AlgebraicNumbers := (fun a => f.eval a)^[n] x
def IsInjEqPred6 (f : AlgebraicNumbers[X]) (x : AlgebraicNumbers) : Prop := Function.Injective (abelian_heights_le_lem_94 f x)

def CombinatoricsGraphNs772 {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def CombinatoricsGraphNs4 {I : Type} (w : I → AlgebraicNumbers) : Prop :=
  ∃ (r : ℕ) (β : Fin r → AlgebraicNumbers) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def IsFinrankEqPred22 (f g : AlgebraicNumbers[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : AlgebraicNumbers) (m n : I → ℕ),
  IsInjEqPred6 f x → IsInjEqPred6 g y → Tendsto m U atTop → Tendsto n U atTop →
  CoreArithmeticNs818 U ![fun t => abelian_heights_le_lem_94 f x (m t), fun t => abelian_heights_le_lem_94 g y (n t)] → CombinatoricsGraphNs772 U m n

def CoreArithmeticNs146 {ι : Type} (f : ι → AlgebraicNumbers[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → AlgebraicNumbers)
  (n : ι → I → ℕ), (∀ i ∈ s, IsInjEqPred6 (f i) (x i) ∧ Tendsto (n i) U atTop) →
  CoreArithmeticNs818 U (fun i : {i // i ∈ s} => fun t => abelian_heights_le_lem_94 (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', CombinatoricsGraphNs772 U (n i) (n j)) ∧ CoreArithmeticNs818 U (fun i : {i // i ∈ s'} => fun t => abelian_heights_le_lem_94 (f i.1) (x i.1) (n i.1 t))
end ArtinGaloisNs2408
