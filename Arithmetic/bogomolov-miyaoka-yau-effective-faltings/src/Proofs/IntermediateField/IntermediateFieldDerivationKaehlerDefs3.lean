import Mathlib

namespace aux_sym_5167.AuxNs6291

open scoped Classical

class AuxNs699 (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  fld_78 : IsAlgClosed k
  fld_2218 : CharZero k
  aux_sym_1031 : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure aux_sym_9762 (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  alg_hom_fld_13 : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace aux_sym_9762

variable (P : aux_sym_9762 k F)

noncomputable def localRingDef_6 (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def aux_sym_61 (a : F) : ℤ :=
  if a ∈ P.R then (P.localRingDef_6 a : ℤ) else -(P.localRingDef_6 a⁻¹ : ℤ)

def aux_decl_218 (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.aux_sym_61 a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def aux_sym_350 : F :=
  if h : ∃ z : F, P.aux_sym_61 z = 1 then Classical.choose h else 0

noncomputable def aux_decl_320 (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.aux_sym_61 f))
  | n + 1 => (aux_decl_320 z f n - algebraMap k F (P.val (aux_decl_320 z f n))) / z

noncomputable def aux_decl_4 (z : F) (i : ℤ) (f : F) : k :=
  if i < P.aux_sym_61 f then 0 else P.val (P.aux_decl_320 z f (i - P.aux_sym_61 f).toNat)

noncomputable def aux_decl_412 (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.aux_decl_4 z i f).IsPWO then ⟨fun i => P.aux_decl_4 z i f, h⟩ else 0

end aux_sym_9762

abbrev AuxNs84 (k F : Type) [Field k] [Field F] [Algebra k F] := aux_sym_9762 k F →₀ ℤ

namespace AuxNs84

def aux_sym_377 (D : AuxNs84 k F) : ℤ := D.sum fun _ n => n

noncomputable def auxDef_165 (φ : aux_sym_9762 k F → ℤ) : AuxNs84 k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end AuxNs84

noncomputable def aux_decl_448 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    AuxNs84 k F :=
  AuxNs84.auxDef_165 fun P : aux_sym_9762 k F => P.aux_sym_61 f

noncomputable def aux_sym_2217 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : AuxNs84 k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) f}

noncomputable def kaehlerSubmoduleDef (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : aux_sym_9762 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def aux_sym_2928 (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (kaehlerSubmoduleDef k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : AuxNs84 k F :=
  AuxNs84.auxDef_165 fun P : aux_sym_9762 k F => -(P.aux_sym_61 (Φ.D P.aux_sym_350))

noncomputable def R (n : ℤ) (E : AuxNs84 k F) : Submodule k F :=
  aux_sym_2217 k (n • Φ.K + E)

noncomputable def aux_sym_81 (P : aux_sym_9762 k F) (f : F) : k :=
  P.aux_decl_4 P.aux_sym_350 (-1) (f / Φ.D P.aux_sym_350)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem aux_ne_lem_3 [FiniteDimensional F E] (Q : aux_sym_9762 k E) :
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

def aux_sym_9762.aux_sym_277 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : aux_sym_9762 k E) : aux_sym_9762 k F where
  R := Q.R.comap (algebraMap F E)
  alg_hom_fld_13 c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.alg_hom_fld_13 c
  ne_top := aux_ne_lem_3 Q

noncomputable def aux_sym_9762.aux_sym_5212 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : aux_sym_9762 k E) : ℕ :=
  (Q.aux_sym_61 (algebraMap F E (Q.aux_sym_277 F).aux_sym_350)).toNat

end Ext

structure AuxNs1877 (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def aux_sym_9762.aux_sym_166 {F' : Type} [Field F'] [Algebra k F'] (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) :
    aux_sym_9762 k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  alg_hom_fld_13 c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.alg_hom_fld_13 (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end aux_sym_5167.AuxNs6291
