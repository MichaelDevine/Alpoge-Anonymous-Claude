module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class CoreArithmeticNs2252 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def CoreArithmeticNs226 := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev CoreArithmeticNs1746 := CoreArithmeticNs226 k F →₀ ℤ

variable {k F}

def CoreArithmeticNs226.nat_deg_exists_lem (P : CoreArithmeticNs226 k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev IsConvexMeasureExistsPred2 (P : CoreArithmeticNs226 k F) : CoreArithmeticNs1746 k F := Finsupp.single P 1

open Classical in
def CoreArithmeticNs226.ev (P : CoreArithmeticNs226 k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def CoreArithmeticNs226.u (P : CoreArithmeticNs226 k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def val_iff_lem_160 (f : F) : CoreArithmeticNs1746 k F :=
  if h : (Function.support fun P : CoreArithmeticNs226 k F => P.nat_deg_exists_lem f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def submoduleDef_110 : Submodule ℤ (CoreArithmeticNs1746 k F) := .span ℤ (Set.range (val_iff_lem_160 k : F → CoreArithmeticNs1746 k F))

def MatrixLinearNs2008 (D : CoreArithmeticNs1746 k F) : Submodule k (CoreArithmeticNs226 k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def matrixDef_200 (D : CoreArithmeticNs1746 k F) : Submodule k F := (MatrixLinearNs2008 D).comap (LinearMap.pi fun _ => LinearMap.id)

def tensorLiouvilleDef_12 (D : CoreArithmeticNs1746 k F) : ℕ := finrank k (matrixDef_200 D)

variable (k F) in
def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : CoreArithmeticNs1746 k F, N ≤ D.degree → (tensorLiouvilleDef_12 D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def genus : ℕ := if h : ∃ g, Genus k F g then h.choose else 0

structure ArtinGaloisNs196 (ω : (CoreArithmeticNs226 k F → F) →ₗ[k] k) (W : CoreArithmeticNs1746 k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : CoreArithmeticNs1746 k F, (∀ α ∈ MatrixLinearNs2008 D, ω α = 0) ↔ D ≤ W

def LinearRecurrenceNs6 (W : CoreArithmeticNs1746 k F) : Prop :=
  ∀ D : CoreArithmeticNs1746 k F, (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1 + tensorLiouvilleDef_12 (W - D)

def SchemesCurvesNs732 (d : Derivation k F F) (W : CoreArithmeticNs1746 k F) : Prop := ∀ P : CoreArithmeticNs226 k F, W P = -P.nat_deg_exists_lem (d P.u)

end

@[ext] structure ArtinGaloisNs82 (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def ArtinGaloisNs82.comp (n : ArtinGaloisNs82 k' E k'' G) (m : ArtinGaloisNs82 k F k' E) : ArtinGaloisNs82 k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (ArtinGaloisNs82 k F k F) where
  mul := ArtinGaloisNs82.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : ArtinGaloisNs82 k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def ArtinGaloisNs82.deg_ne_lem (m : ArtinGaloisNs82 k F k' E) : ℕ := finrank m.φ.fieldRange E

def ArtinGaloisNs82.Over (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) (P : CoreArithmeticNs226 k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def ArtinGaloisNs82.tensor_liouville_le_lem_2 [Nonempty (CoreArithmeticNs226 k F)] (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) : CoreArithmeticNs226 k F :=
  Classical.epsilon (m.Over Q)

def ArtinGaloisNs82.e [Nonempty (CoreArithmeticNs226 k F)] (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) : ℤ := Q.nat_deg_exists_lem (m.φ (m.tensor_liouville_le_lem_2 Q).u)

def ArtinGaloisNs82.ArtinGaloisNs90 [Nonempty (CoreArithmeticNs226 k F)] (m : ArtinGaloisNs82 k F k' E) : Prop := ∀ Q, m.e Q = 1

def ArtinGaloisNs82.push [Nonempty (CoreArithmeticNs226 k F)] (m : ArtinGaloisNs82 k F k' E) : CoreArithmeticNs1746 k' E →ₗ[ℤ] CoreArithmeticNs1746 k F :=
  Finsupp.lmapDomain ℤ ℤ m.tensor_liouville_le_lem_2

def ArtinGaloisNs82.pull [Nonempty (CoreArithmeticNs226 k F)] (m : ArtinGaloisNs82 k F k' E) : CoreArithmeticNs1746 k F →ₗ[ℤ] CoreArithmeticNs1746 k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.tensor_liouville_le_lem_2 Q = P), m.e Q • IsConvexMeasureExistsPred2 Q

def ArtinGaloisNs82.val_iff_lem_8 (m : ArtinGaloisNs82 k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end ArtinGaloisNs1868.V

end
