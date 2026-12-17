module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace aux_sym_4249

class AuxClass (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def auxDef_9505 : Type := ℕ
instance : DecidableEq auxDef_9505 := inferInstanceAs (DecidableEq ℕ)
instance : AuxClass auxDef_9505 := ⟨fun _ => 2, fun _ => le_rfl⟩

def aux_sym_247 : Type := ℕ × ℕ
instance : DecidableEq aux_sym_247 := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : AuxClass aux_sym_247 := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [AuxClass N] [DecidableEq N]

abbrev auxDef_77 : Type := (n : N) → Fin (AuxClass.size n)

abbrev aux_sym_384 : Type := Setoid (auxDef_77 N)

variable {N}

instance (n : N) : NeZero (AuxClass.size n) := ⟨by have := AuxClass.two_le n; omega⟩

def aux_sym_3124 (I : Finset N) : aux_sym_384 N := Setoid.ker fun (ω : auxDef_77 N) (n : I) => ω n

def aux_sym_90 (I : Finset N) : aux_sym_384 N := Setoid.ker fun (ω : auxDef_77 N) (n : {n // n ∉ I}) => ω n

def aux_sym_384.aux_sym_7508 (Y : aux_sym_384 N) (I : Finset N) : Prop := aux_sym_3124 I ≤ Y

def Renaming (g : Equiv.Perm (auxDef_77 N)) (I : Finset N) : Prop :=
  (∀ ω, (aux_sym_90 I) (g ω) ω) ∧ ∀ ω ω', (aux_sym_3124 I) ω ω' → (aux_sym_3124 I) (g ω) (g ω')

def AuxNs4763 (g : Equiv.Perm (auxDef_77 N)) : Prop := ∃ I, Renaming g I

def aux_sym_384.move (g : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : aux_sym_384 N := Setoid.comap g.symm Y

def aux_sym_383 (I : Finset N) (a : (n : I) → Fin (AuxClass.size (n : N))) : auxDef_77 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def aux_sym_6188 (I : Finset N) (Y : aux_sym_384 N) : ℝ :=
  𝔼 a : (n : I) → Fin (AuxClass.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (AuxClass.size (n : N)) =>
      Y (aux_sym_383 I a) (aux_sym_383 I b)) : ℝ)

abbrev aux_sym_1917 (N : Type) [AuxClass N] : Type := ℝ → Setoid ((n : N) → Fin (AuxClass.size n))

namespace aux_sym_1917

def aux_decl_158 (x : aux_sym_1917 N) (I : Finset N) (t : ℝ) : aux_sym_384 N := x t ⊔ aux_sym_3124 I

structure AuxNs6217 (x : aux_sym_1917 N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → aux_sym_384.aux_sym_7508 (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.aux_decl_158 I t ⊓ aux_sym_90 I

def AuxNs392 (x : aux_sym_1917 N) : Prop := ∃ I, x.AuxNs6217 I
def AuxNs423 (x : aux_sym_1917 N) : Prop := x.AuxNs392 ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : aux_sym_384 N) : aux_sym_1917 N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def aux_sym_8411 (Y : aux_sym_384 N) (I : Finset N) : aux_sym_1917 N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ aux_sym_90 I else ⊤
noncomputable def aux_sym_256 : aux_sym_1917 N := F ⊤
noncomputable def aux_sym_226 (ξ : ℝ) (x : aux_sym_1917 N) : aux_sym_1917 N := fun t => x (t / ξ)
noncomputable def add (x x' : aux_sym_1917 N) : aux_sym_1917 N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (auxDef_77 N)) (x : aux_sym_1917 N) : aux_sym_1917 N := fun t => aux_sym_384.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : aux_sym_1917 N) : aux_sym_1917 N :=
  fun t => if t ≤ 0 then x.aux_decl_158 I (t - ϱ) ⊓ aux_sym_90 I else x.aux_decl_158 I (t - ϱ)

def AuxNs6159 (I : Finset N) (x x' : aux_sym_1917 N) : Prop :=
  x.AuxNs6217 I ∧ x'.AuxNs6217 I ∧ ∀ s t, x.aux_decl_158 I s ≤ x'.aux_decl_158 I t ∨ x'.aux_decl_158 I t ≤ x.aux_decl_158 I s

noncomputable def aux_sym_217 (x : aux_sym_1917 N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ aux_sym_6188 I (x.aux_decl_158 I t)}

noncomputable def aux_sym_4755 (I : Finset N) (x x' : aux_sym_1917 N) : ℝ :=
  ∫ h in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), x.aux_sym_217 I h * x'.aux_sym_217 I h

noncomputable def integralFinsetDef (I : Finset N) (x x' : aux_sym_1917 N) : ℝ :=
  √(∫ h in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), (x.aux_sym_217 I h - x'.aux_sym_217 I h) ^ 2)

end aux_sym_1917

structure aux_sym_10109 (N : Type) [AuxClass N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → aux_sym_1917 N
  β : κ → ℝ

namespace aux_sym_10109
variable {ρ κ ρ' κ' : Type}

def AuxNs91 [DecidableEq ρ] (Q : aux_sym_1917 N → Prop) (s : aux_sym_10109 N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def aux_sym_7508 (s : aux_sym_10109 N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).AuxNs6217 I

def aux_sym_55 (s : aux_sym_10109 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 N ρ' κ') : aux_sym_10109 N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def aux_sym_39 (s : aux_sym_10109 N ρ κ) (s' : aux_sym_10109 N ρ' κ') : aux_sym_10109 N (ρ ⊕ ρ') (κ ⊕ κ') := s.aux_sym_55 0 s'

def aux_decl_431 [DecidableEq ρ] (x : ρ → aux_sym_1917 N) (β : ρ → ℝ) : aux_sym_10109 N ρ ρ := ⟨1, x, β⟩

def auxDef_11642 (f : aux_sym_1917 N → aux_sym_1917 N) (s : aux_sym_10109 N ρ κ) : aux_sym_10109 N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def aux_sym_2890 (s : aux_sym_10109 N ρ κ) (β : κ → ℝ) : aux_sym_10109 N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def aux_sym_226 (ξ : ℝ) (s : aux_sym_10109 N ρ κ) : aux_sym_10109 N ρ κ :=
  ⟨s.v, fun i => (s.x i).aux_sym_226 ξ, fun i => ξ * s.β i⟩

def aux_decl_835 [DecidableEq κ] (s : aux_sym_10109 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : aux_sym_10109 N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def aux_sym_352 (x x' : aux_sym_1917 N) (ϑ : ℝ) : aux_sym_10109 N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end aux_sym_10109

abbrev auxDef_6965 (N : Type) [AuxClass N] : Type 1 := ∀ {ρ κ : Type}, aux_sym_10109 N ρ κ → ℝ

structure MatrixSumStruct2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def matrixLogSumDef {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def sumDef_25 {ρ κ : Type} [Fintype κ] (J : auxDef_6965 N) (s : aux_sym_10109 N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.aux_sym_2890 β)

structure AuxNs263 (Q : aux_sym_1917 N → Prop) (f : auxDef_6965 N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : aux_sym_10109 N ρ κ) (s' : aux_sym_10109 N ρ' κ'), s.AuxNs91 Q → s'.AuxNs91 Q →
    f (s.aux_sym_39 s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → aux_sym_1917 N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (aux_sym_10109.aux_decl_431 x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : aux_sym_10109 N ρ κ) (s' : aux_sym_10109 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.AuxNs91 Q → s'.AuxNs91 Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  aux_sym_9805 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : aux_sym_10109 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 N ρ' κ'), s.AuxNs91 Q → s'.AuxNs91 Q →
    (s.aux_sym_55 u s').AuxNs91 Q → f (s.aux_sym_39 s') ≤ f (s.aux_sym_55 u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ)
    (g : Equiv.Perm (auxDef_77 N)), s.AuxNs91 Q → AuxNs4763 g → f (s.auxDef_11642 (aux_sym_1917.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (I I' : Finset N)
    (x' : aux_sym_1917 N), s.AuxNs91 Q → s.aux_sym_7508 I → Q x' → x'.AuxNs6217 I' → Disjoint I I' →
    f (s.auxDef_11642 fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (c : ℝ),
    s.AuxNs91 Q → f (s.aux_sym_2890 fun i => s.β i + c) = f s + Fintype.card ρ * c

structure AuxNs6835 (Q : aux_sym_1917 N → Prop) (J : auxDef_6965 N) (Δ : ℕ → auxDef_6965 N) : Prop where
  aux_sym_8186 : ∀ ℓ, ℓ.Prime → AuxNs263 Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : aux_sym_10109 N ρ κ) (i : κ), s.AuxNs91 Q → (s.aux_decl_835 i ℓ 1).AuxNs91 Q → Δ ℓ (s.aux_decl_835 i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ),
    s.AuxNs91 Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, sumDef_25 J s sh ∧ MatrixSumStruct2 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ matrixLogSumDef s.v w + ε

noncomputable def integralDef_4 (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure AuxNs6188 (Q : aux_sym_1917 N → Prop) (J : auxDef_6965 N) (Δ : ℕ → auxDef_6965 N) : Prop where
  aux_sym_8186 : AuxNs263 Q J
  aux_sym_1155 : AuxNs6835 Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : aux_sym_10109 N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.AuxNs91 Q → (s.aux_decl_835 i q 0).AuxNs91 Q → J (s.aux_decl_835 i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ) (ξ : ℝ), 0 < ξ →
    s.AuxNs91 Q → J (s.aux_sym_226 ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 N ρ κ), s.AuxNs91 Q →
    ConvexOn ℝ Set.univ fun β => J (s.aux_sym_2890 β)
  pair : ∀ (I : Finset N) (x x' : aux_sym_1917 N) (ϑ : ℝ), Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
    J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ

noncomputable def prodDef_43 (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end aux_sym_4249
