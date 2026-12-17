import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace AuxNs5292
abbrev aux_sym_4014 : Type := AlgebraicClosure ℚ

def AuxNs5436 {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure aux_decl_312 (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] where
  S : IntermediateField aux_sym_4014 Ω
  K : IntermediateField aux_sym_4014 Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  aux_sym_4237 : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  aux_sym_3864 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation aux_sym_4014 Ω Ω) (i : ι),
    AlgebraicIndependent aux_sym_4014 y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin aux_sym_4014 (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure AuxNs1460 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (H : aux_decl_312 Ω) where
  f : aux_sym_4014[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def aux_decl_466 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (f : aux_sym_4014[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def auxDef_9828 (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def aux_sym_2032 {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → aux_sym_4014) : Prop :=
  ∃ P : MvPolynomial ι aux_sym_4014, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def aux_sym_1032 (f : aux_sym_4014[X]) (x : aux_sym_4014) (n : ℕ) : aux_sym_4014 := (fun a => f.eval a)^[n] x
def polyDef_149 (f : aux_sym_4014[X]) (x : aux_sym_4014) : Prop := Function.Injective (aux_sym_1032 f x)

def aux_sym_7859 {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def aux_sym_87 {I : Type} (w : I → aux_sym_4014) : Prop :=
  ∃ (r : ℕ) (β : Fin r → aux_sym_4014) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def aux_decl_789 (f g : aux_sym_4014[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : aux_sym_4014) (m n : I → ℕ),
  polyDef_149 f x → polyDef_149 g y → Tendsto m U atTop → Tendsto n U atTop →
  aux_sym_2032 U ![fun t => aux_sym_1032 f x (m t), fun t => aux_sym_1032 g y (n t)] → aux_sym_7859 U m n

def AuxNs292 {ι : Type} (f : ι → aux_sym_4014[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → aux_sym_4014)
  (n : ι → I → ℕ), (∀ i ∈ s, polyDef_149 (f i) (x i) ∧ Tendsto (n i) U atTop) →
  aux_sym_2032 U (fun i : {i // i ∈ s} => fun t => aux_sym_1032 (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', aux_sym_7859 U (n i) (n j)) ∧ aux_sym_2032 U (fun i : {i // i ∈ s'} => fun t => aux_sym_1032 (f i.1) (x i.1) (n i.1 t))
end AuxNs5292
