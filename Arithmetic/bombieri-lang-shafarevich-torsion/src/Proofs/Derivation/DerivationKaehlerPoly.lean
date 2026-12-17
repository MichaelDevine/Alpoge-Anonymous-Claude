module
public import Proofs.Derivation.DerivationKaehlerMvpolyDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def derivationDef_110 (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem aux_eq_lem_14368 (z : DualNumber R) : derivationDef_110 R z = inl z.snd := rfl

noncomputable def polyRingHomAlgHomDef_3 (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem kaehler_poly_eq_lem (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def aux_sym_3970 (π : B →+* R) : aux_sym_2482 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := polyRingHomAlgHomDef_3 π
  aux_sym_6228 b := by simp [polyRingHomAlgHomDef_3]
  injective := inl_injective
  fld_630 := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • polyRingHomAlgHomDef_3 π X := by
      ext <;> simp [polyRingHomAlgHomDef_3, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  aux_sym_4269 _ := ⊤
  aux_sym_7565 _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  aux_sym_622 _ := trivial
  fld_2150 := rfl
  aux_sym_9511 _ _ _ := trivial
  fld_421 _ _ := le_rfl
  fld_2070 _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  fld_2215 _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  derivation_fld _ := derivative'
  field _ := derivationDef_110 R
  fld_181 _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [polyRingHomAlgHomDef_3, aux_eq_lem_14368, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : derivationDef_110 R (polyRingHomAlgHomDef_3 π X) = polyRingHomAlgHomDef_3 π (derivative' X) := by
        simp [polyRingHomAlgHomDef_3, aux_eq_lem_14368]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  fld_2992 _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using kaehler_poly_eq_lem v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def ringHomDef_3 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def polyRingHomDef_2 (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (aux_sym_3970 π).AuxStruct150 (aux_sym_3970 π') where
  onBase := ψ
  ring_hom_fld_5 := mapRingHom ψ
  aux_sym_9295 := φ
  onFun := ringHomDef_3 φ
  matrix := 1
  alg_hom_fld_37 b := by simp
  alg_hom_fld_15 r := by ext <;> simp [algebraMap_eq_inl, ringHomDef_3]
  fld_2688 v := by
    have : (polyRingHomAlgHomDef_3 π').comp (mapRingHom ψ) = (ringHomDef_3 φ).comp (polyRingHomAlgHomDef_3 π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [polyRingHomAlgHomDef_3, ringHomDef_3, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  fld_1017 _ _ _ := trivial
  fld_2804 _ _ _ := trivial
  fld_1696 _ := map_one _
  sum_fld_2 b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [aux_sym_3970, aux_eq_lem_14368, ringHomDef_3]

theorem poly_i_union_eq_lem (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def aux_sym_3532 (π : B →+* R) : (aux_sym_3970 π).RingHomAlgHomIUnionStruct where
  fld_600 d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  i_union_fld_3 := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  i_union_fld := top_unique fun v _ => poly_i_union_eq_lem v
  fld_2468 _ v _ := by simpa [aux_sym_3970] using poly_i_union_eq_lem v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def aux_sym_9223 (π : B →+* R) : (aux_sym_3970 π).aux_sym_5061 Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (aux_sym_3970 π).aux_sym_4531.subtype

theorem of_ring_hom_lem_22 (π : B →+* R) : (aux_sym_9223 π).AuxStruct11 := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [aux_sym_9223, Subsingleton.elim a 0]

noncomputable def aux_sym_9004 (O : Type) [CommRing O] :
    AuxNs1260 O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  aux_sym_4559 _ _ := by simp
  expand b := by simpa using kaehler_poly_eq_lem b

end aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299
