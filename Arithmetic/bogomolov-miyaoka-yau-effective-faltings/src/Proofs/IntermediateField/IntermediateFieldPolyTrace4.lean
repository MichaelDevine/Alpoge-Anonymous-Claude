module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  fld_1693 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def aux_sym_327 : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def AuxNs19 (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def AuxNs314 (D : ℕ) (u : K) : Prop :=
  η.AuxNs19 u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def aux_sym_131 (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def polyTraceDef (u : K) : F[X] := η.aux_sym_131 (Algebra.trace F⟮η.T⟯ K u)

def polyFinsetCoeffDef (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.aux_sym_327 + 1), monomial j (η.aux_sym_131 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem aux_eq_lem_15035 (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem aux_eq_lem_9717 (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [aux_eq_lem_15035, pow_add]; ring

theorem aux_injective_lem_157 (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.fld_1693)

theorem aux_lt_lem_2 : 0 < η.aux_sym_327 := finrank_pos

end Frame

end aux_sym_5167.aux_sym_3096
