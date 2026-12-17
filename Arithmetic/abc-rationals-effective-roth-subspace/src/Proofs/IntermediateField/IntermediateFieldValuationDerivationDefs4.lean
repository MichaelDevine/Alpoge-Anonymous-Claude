module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class aux_sym_6047 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def aux_sym_360 := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev aux_sym_4569 := aux_sym_360 k F →₀ ℤ

variable {k F}

def aux_sym_360.aux_sym_61 (P : aux_sym_360 k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev aux_sym_283 (P : aux_sym_360 k F) : aux_sym_4569 k F := Finsupp.single P 1

open Classical in
def aux_sym_360.ev (P : aux_sym_360 k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def aux_sym_360.u (P : aux_sym_360 k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def aux_sym_3308 (f : F) : aux_sym_4569 k F :=
  if h : (Function.support fun P : aux_sym_360 k F => P.aux_sym_61 f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def submoduleDef_46 : Submodule ℤ (aux_sym_4569 k F) := .span ℤ (Set.range (aux_sym_3308 k : F → aux_sym_4569 k F))

def aux_sym_7833 (D : aux_sym_4569 k F) : Submodule k (aux_sym_360 k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def aux_sym_2217 (D : aux_sym_4569 k F) : Submodule k F := (aux_sym_7833 D).comap (LinearMap.pi fun _ => LinearMap.id)

def aux_sym_284 (D : aux_sym_4569 k F) : ℕ := finrank k (aux_sym_2217 D)

variable (k F) in
def AuxNs3968 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : aux_sym_4569 k F, N ≤ D.degree → (aux_sym_284 D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def aux_sym_2928 : ℕ := if h : ∃ g, AuxNs3968 k F g then h.choose else 0

structure AuxNs688 (ω : (aux_sym_360 k F → F) →ₗ[k] k) (W : aux_sym_4569 k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : aux_sym_4569 k F, (∀ α ∈ aux_sym_7833 D, ω α = 0) ↔ D ≤ W

def AuxNs171 (W : aux_sym_4569 k F) : Prop :=
  ∀ D : aux_sym_4569 k F, (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1 + aux_sym_284 (W - D)

def AuxNs5102 (d : Derivation k F F) (W : aux_sym_4569 k F) : Prop := ∀ P : aux_sym_360 k F, W P = -P.aux_sym_61 (d P.u)

end

@[ext] structure aux_sym_328 (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def aux_sym_328.comp (n : aux_sym_328 k' E k'' G) (m : aux_sym_328 k F k' E) : aux_sym_328 k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (aux_sym_328 k F k F) where
  mul := aux_sym_328.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def aux_sym_328.aux_sym_378 {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : aux_sym_328 k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def aux_sym_328.aux_sym_377 (m : aux_sym_328 k F k' E) : ℕ := finrank m.φ.fieldRange E

def aux_sym_328.Over (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) (P : aux_sym_360 k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def aux_sym_328.aux_sym_81 [Nonempty (aux_sym_360 k F)] (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) : aux_sym_360 k F :=
  Classical.epsilon (m.Over Q)

def aux_sym_328.e [Nonempty (aux_sym_360 k F)] (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) : ℤ := Q.aux_sym_61 (m.φ (m.aux_sym_81 Q).u)

def aux_sym_328.AuxNs454 [Nonempty (aux_sym_360 k F)] (m : aux_sym_328 k F k' E) : Prop := ∀ Q, m.e Q = 1

def aux_sym_328.push [Nonempty (aux_sym_360 k F)] (m : aux_sym_328 k F k' E) : aux_sym_4569 k' E →ₗ[ℤ] aux_sym_4569 k F :=
  Finsupp.lmapDomain ℤ ℤ m.aux_sym_81

def aux_sym_328.pull [Nonempty (aux_sym_360 k F)] (m : aux_sym_328 k F k' E) : aux_sym_4569 k F →ₗ[ℤ] aux_sym_4569 k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.aux_sym_81 Q = P), m.e Q • aux_sym_283 Q

def aux_sym_328.aux_sym_225 (m : aux_sym_328 k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end aux_sym_6463.V

end
