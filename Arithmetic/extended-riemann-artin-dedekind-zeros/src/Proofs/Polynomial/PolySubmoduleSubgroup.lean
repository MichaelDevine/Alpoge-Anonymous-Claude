module

public import Proofs.Submodule.SubmoduleSubgroupPrime
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace aux_sym_10207.PolySubmoduleNs4

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem aux_lem_15680 (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def aux_sym_7358 (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem iff_of_complex_lem_103 {χ : A → ℂ} {v : W} : v ∈ aux_sym_7358 τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [aux_sym_7358, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem aux_eq_lem_5759 (χ : A → ℂ) :
    aux_sym_7358 τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((aux_lem_15680 τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem aux_lem_32961 (h_step_30459 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, h_step_30459 _ a.2 _ b.2]

theorem aux_lem_21682 (h_step_30459 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (aux_sym_7358 τ A) := by
  rw [show aux_sym_7358 τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (aux_eq_lem_5759 τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (aux_lem_32961 τ h_step_30459 b a) φ

theorem i_sup_eq_lem_77 (h_step_30459 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, aux_sym_7358 τ A χ = ⊤ := by
  simp_rw [aux_eq_lem_5759]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => aux_lem_32961 τ h_step_30459 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def complexDef_316 (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem eq_of_complex_lem_725 (χ : A → ℂ) : complexDef_316 hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem eq_of_complex_lem_1108 (g h : H) (χ : A → ℂ) :
    complexDef_316 hA (g * h) χ = complexDef_316 hA g (complexDef_316 hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem mem_of_complex_lem_4 (g : H) (χ : A → ℂ) :
    ∀ v ∈ aux_sym_7358 τ A χ, τ g v ∈ aux_sym_7358 τ A (complexDef_316 hA g χ) := by
  intro v aux_sym_6589
  rw [iff_of_complex_lem_103] at aux_sym_6589 ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    aux_sym_6589 ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem ne_of_complex_lem_10 (g : H) {χ : A → ℂ} (hχ : aux_sym_7358 τ A χ ≠ ⊥) :
    aux_sym_7358 τ A (complexDef_316 hA g χ) ≠ ⊥ := by
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, mem_of_complex_lem_4 τ hA g χ v aux_sym_6589, fun h => aux_sym_10642 ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def auxDef_183 : MulAction H {χ : A → ℂ // aux_sym_7358 τ A χ ≠ ⊥} where
  smul g χ := ⟨complexDef_316 hA g χ.1, ne_of_complex_lem_10 τ hA g χ.2⟩
  one_smul χ := Subtype.ext (eq_of_complex_lem_725 hA χ.1)
  mul_smul g h χ := Subtype.ext (eq_of_complex_lem_1108 hA g h χ.1)

end aux_sym_10207.PolySubmoduleNs4
