module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace PlacedTensorLiouville

class ConvexMeasureTypeclass (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def matrixDef_658 : Type := ℕ
instance : DecidableEq matrixDef_658 := inferInstanceAs (DecidableEq ℕ)
instance : ConvexMeasureTypeclass matrixDef_658 := ⟨fun _ => 2, fun _ => le_rfl⟩

def CombinatoricsGraphNs16 : Type := ℕ × ℕ
instance : DecidableEq CombinatoricsGraphNs16 := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : ConvexMeasureTypeclass CombinatoricsGraphNs16 := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [ConvexMeasureTypeclass N] [DecidableEq N]

abbrev ConvexMeasureStruct2 : Type := (n : N) → Fin (ConvexMeasureTypeclass.size n)

abbrev ConvexMeasureNs106 : Type := Setoid (ConvexMeasureStruct2 N)

variable {N}

instance (n : N) : NeZero (ConvexMeasureTypeclass.size n) := ⟨by have := ConvexMeasureTypeclass.two_le n; omega⟩

def coreArithmeticDef_826 (I : Finset N) : ConvexMeasureNs106 N := Setoid.ker fun (ω : ConvexMeasureStruct2 N) (n : I) => ω n

def IsTensorLiouvilleLtPred (I : Finset N) : ConvexMeasureNs106 N := Setoid.ker fun (ω : ConvexMeasureStruct2 N) (n : {n // n ∉ I}) => ω n

def ConvexMeasureNs106.ArtinGaloisNs2186 (Y : ConvexMeasureNs106 N) (I : Finset N) : Prop := coreArithmeticDef_826 I ≤ Y

def Renaming (g : Equiv.Perm (ConvexMeasureStruct2 N)) (I : Finset N) : Prop :=
  (∀ ω, (IsTensorLiouvilleLtPred I) (g ω) ω) ∧ ∀ ω ω', (coreArithmeticDef_826 I) ω ω' → (coreArithmeticDef_826 I) (g ω) (g ω')

def ConvexMeasureNs1526 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : Prop := ∃ I, Renaming g I

def ConvexMeasureNs106.move (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : ConvexMeasureNs106 N := Setoid.comap g.symm Y

def extend_2 (I : Finset N) (a : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))) : ConvexMeasureStruct2 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def artinGaloisDef_934 (I : Finset N) (Y : ConvexMeasureNs106 N) : ℝ :=
  𝔼 a : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) =>
      Y (extend_2 I a) (extend_2 I b)) : ℝ)

abbrev ConvexMeasureNs406 (N : Type) [ConvexMeasureTypeclass N] : Type := ℝ → Setoid ((n : N) → Fin (ConvexMeasureTypeclass.size n))

namespace ConvexMeasureNs406

def core_arithmetic_eq_lem_110 (x : ConvexMeasureNs406 N) (I : Finset N) (t : ℝ) : ConvexMeasureNs106 N := x t ⊔ coreArithmeticDef_826 I

structure ConvexMeasureNs1992 (x : ConvexMeasureNs406 N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → ConvexMeasureNs106.ArtinGaloisNs2186 (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.core_arithmetic_eq_lem_110 I t ⊓ IsTensorLiouvilleLtPred I

def CombinatoricsGraphNs34 (x : ConvexMeasureNs406 N) : Prop := ∃ I, x.ConvexMeasureNs1992 I
def Chain2 (x : ConvexMeasureNs406 N) : Prop := x.CombinatoricsGraphNs34 ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : ConvexMeasureNs106 N) : ConvexMeasureNs406 N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def ArtinGaloisNs2422 (Y : ConvexMeasureNs106 N) (I : Finset N) : ConvexMeasureNs406 N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ IsTensorLiouvilleLtPred I else ⊤
noncomputable def mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N := F ⊤
noncomputable def tensorLiouvilleDef_6 (ξ : ℝ) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N := fun t => x (t / ξ)
noncomputable def add (x x' : ConvexMeasureNs406 N) : ConvexMeasureNs406 N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (ConvexMeasureStruct2 N)) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N := fun t => ConvexMeasureNs106.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N :=
  fun t => if t ≤ 0 then x.core_arithmetic_eq_lem_110 I (t - ϱ) ⊓ IsTensorLiouvilleLtPred I else x.core_arithmetic_eq_lem_110 I (t - ϱ)

def CombinatoricsGraphNs962 (I : Finset N) (x x' : ConvexMeasureNs406 N) : Prop :=
  x.ConvexMeasureNs1992 I ∧ x'.ConvexMeasureNs1992 I ∧ ∀ s t, x.core_arithmetic_eq_lem_110 I s ≤ x'.core_arithmetic_eq_lem_110 I t ∨ x'.core_arithmetic_eq_lem_110 I t ≤ x.core_arithmetic_eq_lem_110 I s

noncomputable def artinGaloisDef_40 (x : ConvexMeasureNs406 N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)}

noncomputable def integralDef_18 (I : Finset N) (x x' : ConvexMeasureNs406 N) : ℝ :=
  ∫ h in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), x.artinGaloisDef_40 I h * x'.artinGaloisDef_40 I h

noncomputable def integralDef_16 (I : Finset N) (x x' : ConvexMeasureNs406 N) : ℝ :=
  √(∫ h in (0 : ℝ)..artinGaloisDef_934 I (coreArithmeticDef_826 I), (x.artinGaloisDef_40 I h - x'.artinGaloisDef_40 I h) ^ 2)

end ConvexMeasureNs406

structure WittSubspaceNs1120 (N : Type) [ConvexMeasureTypeclass N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → ConvexMeasureNs406 N
  β : κ → ℝ

namespace WittSubspaceNs1120
variable {ρ κ ρ' κ' : Type}

def CoreArithmeticModelNs [DecidableEq ρ] (Q : ConvexMeasureNs406 N → Prop) (s : WittSubspaceNs1120 N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def ArtinGaloisNs2186 (s : WittSubspaceNs1120 N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).ConvexMeasureNs1992 I

def core_arithmetic_prop_of_matrix_lem (s : WittSubspaceNs1120 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 N ρ' κ') : WittSubspaceNs1120 N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def core_arithmetic_prop_lem_8 (s : WittSubspaceNs1120 N ρ κ) (s' : WittSubspaceNs1120 N ρ' κ') : WittSubspaceNs1120 N (ρ ⊕ ρ') (κ ⊕ κ') := s.core_arithmetic_prop_of_matrix_lem 0 s'

def prod_eq_lem_8 [DecidableEq ρ] (x : ρ → ConvexMeasureNs406 N) (β : ρ → ℝ) : WittSubspaceNs1120 N ρ ρ := ⟨1, x, β⟩

def convexMeasureDef_724 (f : ConvexMeasureNs406 N → ConvexMeasureNs406 N) (s : WittSubspaceNs1120 N ρ κ) : WittSubspaceNs1120 N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def convexMeasureDef_232 (s : WittSubspaceNs1120 N ρ κ) (β : κ → ℝ) : WittSubspaceNs1120 N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def tensorLiouvilleDef_6 (ξ : ℝ) (s : WittSubspaceNs1120 N ρ κ) : WittSubspaceNs1120 N ρ κ :=
  ⟨s.v, fun i => (s.x i).tensorLiouvilleDef_6 ξ, fun i => ξ * s.β i⟩

def combinatorics_graph_eq_lem_4342 [DecidableEq κ] (s : WittSubspaceNs1120 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : WittSubspaceNs1120 N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def mvpoly_poly_eq_lem_28 (x x' : ConvexMeasureNs406 N) (ϑ : ℝ) : WittSubspaceNs1120 N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end WittSubspaceNs1120

abbrev MatrixStruct66 (N : Type) [ConvexMeasureTypeclass N] : Type 1 := ∀ {ρ κ : Type}, WittSubspaceNs1120 N ρ κ → ℝ

structure MatrixStruct68 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def matrixDef_120 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def IsSumLePred8 {ρ κ : Type} [Fintype κ] (J : MatrixStruct66 N) (s : WittSubspaceNs1120 N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.convexMeasureDef_232 β)

structure CoreArithmeticNs134 (Q : ConvexMeasureNs406 N → Prop) (f : MatrixStruct66 N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ) (s' : WittSubspaceNs1120 N ρ' κ'), s.CoreArithmeticModelNs Q → s'.CoreArithmeticModelNs Q →
    f (s.core_arithmetic_prop_lem_8 s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → ConvexMeasureNs406 N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (WittSubspaceNs1120.prod_eq_lem_8 x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ) (s' : WittSubspaceNs1120 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.CoreArithmeticModelNs Q → s'.CoreArithmeticModelNs Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  det_eq_lem_342 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 N ρ' κ'), s.CoreArithmeticModelNs Q → s'.CoreArithmeticModelNs Q →
    (s.core_arithmetic_prop_of_matrix_lem u s').CoreArithmeticModelNs Q → f (s.core_arithmetic_prop_lem_8 s') ≤ f (s.core_arithmetic_prop_of_matrix_lem u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ)
    (g : Equiv.Perm (ConvexMeasureStruct2 N)), s.CoreArithmeticModelNs Q → ConvexMeasureNs1526 g → f (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (I I' : Finset N)
    (x' : ConvexMeasureNs406 N), s.CoreArithmeticModelNs Q → s.ArtinGaloisNs2186 I → Q x' → x'.ConvexMeasureNs1992 I' → Disjoint I I' →
    f (s.convexMeasureDef_724 fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (c : ℝ),
    s.CoreArithmeticModelNs Q → f (s.convexMeasureDef_232 fun i => s.β i + c) = f s + Fintype.card ρ * c

structure PolynomialRingsNs2322 (Q : ConvexMeasureNs406 N → Prop) (J : MatrixStruct66 N) (Δ : ℕ → MatrixStruct66 N) : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ ℓ, ℓ.Prime → CoreArithmeticNs134 Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : WittSubspaceNs1120 N ρ κ) (i : κ), s.CoreArithmeticModelNs Q → (s.combinatorics_graph_eq_lem_4342 i ℓ 1).CoreArithmeticModelNs Q → Δ ℓ (s.combinatorics_graph_eq_lem_4342 i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ),
    s.CoreArithmeticModelNs Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsSumLePred8 J s sh ∧ MatrixStruct68 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ matrixDef_120 s.v w + ε

noncomputable def integralDef_20 (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure IsModel (Q : ConvexMeasureNs406 N → Prop) (J : MatrixStruct66 N) (Δ : ℕ → MatrixStruct66 N) : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134 Q J
  convex_measure_prop_of_prime_lem : PolynomialRingsNs2322 Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : WittSubspaceNs1120 N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.CoreArithmeticModelNs Q → (s.combinatorics_graph_eq_lem_4342 i q 0).CoreArithmeticModelNs Q → J (s.combinatorics_graph_eq_lem_4342 i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (ξ : ℝ), 0 < ξ →
    s.CoreArithmeticModelNs Q → J (s.tensorLiouvilleDef_6 ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ), s.CoreArithmeticModelNs Q →
    ConvexOn ℝ Set.univ fun β => J (s.convexMeasureDef_232 β)
  pair : ∀ (I : Finset N) (x x' : ConvexMeasureNs406 N) (ϑ : ℝ), Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ

noncomputable def IsAbsLePred114 (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end PlacedTensorLiouville
