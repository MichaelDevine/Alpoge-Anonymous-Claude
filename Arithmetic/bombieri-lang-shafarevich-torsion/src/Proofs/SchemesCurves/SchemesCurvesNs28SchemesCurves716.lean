module
public import Proofs.SchemesCurves.MatrixLinearNs24SchemesCurvesNs262

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def schemesCurvesDef_716 (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem schemes_curves_eq_lem_3510 (z : DualNumber R) : schemesCurvesDef_716 R z = inl z.snd := rfl

noncomputable def derivDef_46 (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem deriv_eq_lem_488 (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def schemesCurvesDef_320 (π : B →+* R) : SchemesCurvesNs262 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := derivDef_46 π
  artin_galois_eq_lem_5758 b := by simp [derivDef_46]
  injective := inl_injective
  prop_fld_456 := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • derivDef_46 π X := by
      ext <;> simp [derivDef_46, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  matrixLinearDef_612 _ := ⊤
  artin_galois_eq_lem_7100 _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  polynomial_rings_mem_lem_22 _ := trivial
  val_fld_4888 := rfl
  prop_fld_2044 _ _ _ := trivial
  prop_fld_320 _ _ := le_rfl
  prop_fld_1638 _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  prop_fld_1754 _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  val_fld_3152 _ := derivative'
  field _ := schemesCurvesDef_716 R
  prop_fld_162 _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [derivDef_46, schemes_curves_eq_lem_3510, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : schemesCurvesDef_716 R (derivDef_46 π X) = derivDef_46 π (derivative' X) := by
        simp [derivDef_46, schemes_curves_eq_lem_3510]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  prop_fld_2400 _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using deriv_eq_lem_488 v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def schemesCurvesDef_36 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def schemesCurvesDef_156 (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (schemesCurvesDef_320 π).SchemesCurvesNs412 (schemesCurvesDef_320 π') where
  onBase := ψ
  val_fld_3996 := mapRingHom ψ
  mvpolyPolySuppDef_80 := φ
  onFun := schemesCurvesDef_36 φ
  matrix := 1
  prop_fld_2260 b := by simp
  prop_fld_790 r := by ext <;> simp [algebraMap_eq_inl, schemesCurvesDef_36]
  prop_fld_2156 v := by
    have : (derivDef_46 π').comp (mapRingHom ψ) = (schemesCurvesDef_36 φ).comp (derivDef_46 π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [derivDef_46, schemesCurvesDef_36, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  prop_fld_750 _ _ _ := trivial
  prop_fld_2246 _ _ _ := trivial
  prop_fld_1334 _ := map_one _
  sum_eq_fld b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [schemesCurvesDef_320, schemes_curves_eq_lem_3510, schemesCurvesDef_36]

theorem abs_exists_lem_194 (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def schemesCurvesDef_280 (π : B →+* R) : (schemesCurvesDef_320 π).DegDegStruct where
  val_fld_1308 d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  prop_fld_1448 := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  deg_eq_fld_2 := top_unique fun v _ => abs_exists_lem_194 v
  prop_fld_1968 _ v _ := by simpa [schemesCurvesDef_320] using abs_exists_lem_194 v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def schemesCurvesDef_750 (π : B →+* R) : (schemesCurvesDef_320 π).MatrixLinearNs1306 Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (schemesCurvesDef_320 π).forms.subtype

theorem schemes_curves_lt_lem_16 (π : B →+* R) : (schemesCurvesDef_750 π).MatrixLinearNs30 := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [schemesCurvesDef_750, Subsingleton.elim a 0]

noncomputable def schemesCurvesDef_726 (O : Type) [CommRing O] :
    SchemesCurvesNs160 O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  prop_fld_942 _ _ := by simp
  expand b := by simpa using deriv_eq_lem_488 b

end Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28
