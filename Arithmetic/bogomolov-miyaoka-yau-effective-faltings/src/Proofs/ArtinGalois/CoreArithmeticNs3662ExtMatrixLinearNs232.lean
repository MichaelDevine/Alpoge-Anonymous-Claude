import Mathlib

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

class MatrixLinearNs232 (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  val_fld_182 : IsAlgClosed k
  val_fld_5046 : CharZero k
  prime_spectrum_abs_mem_lem : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure Place (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  prop_fld_770 : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace Place

variable (P : Place k F)

noncomputable def IsIdealAbsExistsPred6 (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def nat_deg_exists_lem (a : F) : ℤ :=
  if a ∈ P.R then (P.IsIdealAbsExistsPred6 a : ℤ) else -(P.IsIdealAbsExistsPred6 a⁻¹ : ℤ)

def suppSumProdDef (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.nat_deg_exists_lem a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def polynomial_rings_exists_lem_18 : F :=
  if h : ∃ z : F, P.nat_deg_exists_lem z = 1 then Classical.choose h else 0

noncomputable def norm_exists_of_submodule_lem (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.nat_deg_exists_lem f))
  | n + 1 => (norm_exists_of_submodule_lem z f n - algebraMap k F (P.val (norm_exists_of_submodule_lem z f n))) / z

noncomputable def mvpoly_poly_tot_deg_exists_lem (z : F) (i : ℤ) (f : F) : k :=
  if i < P.nat_deg_exists_lem f then 0 else P.val (P.norm_exists_of_submodule_lem z f (i - P.nat_deg_exists_lem f).toNat)

noncomputable def sum_exists_lem_8 (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO then ⟨fun i => P.mvpoly_poly_tot_deg_exists_lem z i f, h⟩ else 0

end Place

abbrev SchemesCurvesNs8 (k F : Type) [Field k] [Field F] [Algebra k F] := Place k F →₀ ℤ

namespace SchemesCurvesNs8

def deg_ne_lem (D : SchemesCurvesNs8 k F) : ℤ := D.sum fun _ n => n

noncomputable def wittCoeffWittDef (φ : Place k F → ℤ) : SchemesCurvesNs8 k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end SchemesCurvesNs8

noncomputable def core_arithmetic_eq_lem_300 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    SchemesCurvesNs8 k F :=
  SchemesCurvesNs8.wittCoeffWittDef fun P : Place k F => P.nat_deg_exists_lem f

noncomputable def matrixDef_200 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : SchemesCurvesNs8 k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : Place k F, P.suppSumProdDef (-(E P)) f}

noncomputable def submoduleDef_60 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : Place k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def genus (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (submoduleDef_60 k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : SchemesCurvesNs8 k F :=
  SchemesCurvesNs8.wittCoeffWittDef fun P : Place k F => -(P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18))

noncomputable def R (n : ℤ) (E : SchemesCurvesNs8 k F) : Submodule k F :=
  matrixDef_200 k (n • Φ.K + E)

noncomputable def tensor_liouville_le_lem_2 (P : Place k F) (f : F) : k :=
  P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 (-1) (f / Φ.D P.polynomial_rings_exists_lem_18)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem polynomial_rings_ne_lem [FiniteDimensional F E] (Q : Place k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def Place.IsPolynomialRingsLePred (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place k E) : Place k F where
  R := Q.R.comap (algebraMap F E)
  prop_fld_770 c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.prop_fld_770 c
  ne_top := polynomial_rings_ne_lem Q

noncomputable def Place.matrix_linear_ne_zero_lem_412 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place k E) : ℕ :=
  (Q.nat_deg_exists_lem (algebraMap F E (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18)).toNat

end Ext

structure CoreArithmeticValuesNs2 (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def Place.convex_measure_le_lem_14 {F' : Type} [Field F'] [Algebra k F'] (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) :
    Place k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  prop_fld_770 c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.prop_fld_770 (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end Arithmetic2.CoreArithmeticNs3662
