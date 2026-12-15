module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  val_fld_3840 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def degree_2 : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def LinearRecurrenceNs (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def MatrixLinearNs102 (D : ℕ) (u : K) : Prop :=
  η.LinearRecurrenceNs u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def mvpolyPolyProdDef (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def artinGaloisDef_116 (u : K) : F[X] := η.mvpolyPolyProdDef (Algebra.trace F⟮η.T⟯ K u)

def coeffSumDef (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.degree_2 + 1), monomial j (η.mvpolyPolyProdDef ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem artin_galois_eq_lem_9534 (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem inj_eq_lem_316 (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [artin_galois_eq_lem_9534, pow_add]; ring

theorem inj_lt_lem_16 (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.val_fld_3840)

theorem finrank_lt_lem : 0 < η.degree_2 := finrank_pos

end Frame

end Arithmetic2.CurveReduction
