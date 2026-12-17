module
public import Proofs.General.AuxLemmas315
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq8
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 MvPolynomial

private theorem aux_eq_lem_16320 : aux_decl_45 (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [aux_decl_45]

private noncomputable def algHomSubalgebraDef : ℤ ≃ₐ[ℤ] aux_decl_45 (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ aux_eq_lem_16320.symm)

private theorem alg_hom_surjective_lem_2 :
    Function.Surjective (algebraMap ℤ (aux_decl_45 (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨algHomSubalgebraDef.symm b, by
    rw [← algHomSubalgebraDef.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance h_step_50375 : IsNoetherianRing (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) alg_hom_surjective_lem_2

private theorem aux_eq_lem_6250 (c : Unit) :
    aux_sym_7565 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [aux_sym_7565, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def auxDef_7744 (c : Unit) :
    aux_decl_45 (RatFunc ℚ) (1 : ℤ) ≃ₐ[aux_decl_45 (RatFunc ℚ) (1 : ℤ)]
      aux_sym_7565 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (aux_eq_lem_6250 c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem alg_hom_surjective_lem_3 (c : Unit) :
    Function.Surjective (algebraMap (aux_decl_45 (RatFunc ℚ) (1 : ℤ))
      (aux_sym_7565 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(auxDef_7744 c).symm x, by
    rw [← (auxDef_7744 c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem aux_lem_19522 :
    Transcendental (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h alg_hom_surjective_lem_2 Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem aux_sym_834 :
    mvpolyAevalDef_39 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 aux_lem_19522).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem submodule_lem_10 (m : ℕ) :
    aux_sym_2433 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [aux_sym_2433, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def aux_sym_4063 (m : ℕ) :
    aux_sym_2433 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[aux_decl_45 (RatFunc ℚ) (1 : ℤ)] aux_decl_45 (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (submodule_lem_10 m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem aux_eq_lem_8566 {m : ℕ}
    (s : aux_sym_2433 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : aux_sym_4063 m s = 1 := by
  rw [aux_sym_4063, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def measureSubmoduleDerivDef :
    AuxNs1344 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  fld_1612 _ j := j.elim0
  volume := 1
  minor _ := 1
  alg_hom_fld_9 _ := by simp
  aux_sym_2128 := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem aux_lem_23850 (c : Unit) : measureSubmoduleDerivDef.kaehlerDerivSumDef c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (alg_hom_surjective_lem_3 c)
  exact Subsingleton.elim _ _

private theorem aux_lem_24680 (c : Unit) :
    Algebra.Smooth (aux_decl_45 (RatFunc ℚ) (1 : ℤ))
      (aux_sym_7565 (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (auxDef_7744 c)

private theorem aux_lem_17422 : Algebra.FormallySmooth ℤ (aux_decl_45 (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv algHomSubalgebraDef

private noncomputable def aux_decl_905 (h : AuxNs41.mvpolyIdealLocalizationDef_6) :
    AuxNs4083 ℤ (RatFunc ℚ) 0 where
  fld_219 := Unit
  fld_1262 := Unit
  Open := Unit
  AuxNs781 := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  aux_sym_9665 _ := RatFunc.X_ne_zero
  fld_817 _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  alg_hom_fld_3 _ := ⟨0, by simp⟩
  deriv j := j.elim0
  fld_1612 _ j := j.elim0
  volume := 1
  minor _ := 1
  fld_2171 := 0
  fld_1433 := 0
  deriv_fld j := j.elim0
  fld_593 _ j := j.elim0
  measure_fld := by simp
  fld_1200 _ := measureSubmoduleDerivDef
  deriv_fld_2 _ j := j.elim0
  fld_2086 _ := rfl
  measure_fld_2 _ := rfl
  aux_sym_6143 _ _ := (map_one _).symm
  smooth _ := aux_lem_24680
  faithful _ := aux_lem_23850
  aux_sym_6678 _ := aux_sym_834
  order := (ring_hom_aeval_le_lem h (fun _ ↦ RatFunc.X_ne_zero) aux_sym_834
    aux_lem_24680).choose
  aux_sym_597 _ := (ring_hom_aeval_le_lem h (fun _ ↦ RatFunc.X_ne_zero) aux_sym_834
    aux_lem_24680).choose_spec
  rank := 0
  projective _ := .of_equiv' (aux_sym_4063 _).symm
  finrank_eq _ := by rw [(aux_sym_4063 _).finrank_eq, Module.finrank_self]
  aux_sym_530 _ _ := 1
  aux_sym_4039 := 0
  fld_381 _ _ := by simp
  form _ _ := (aux_sym_4063 _).toLinearMap
  fld_1752 _ _ _ := by
    rw [map_one]
    exact aux_eq_lem_8566 _ (by simp [aux_sym_4545])
  sum_fld_4 _ := ⟨fun _ ↦ (aux_sym_4063 _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  aux_sym_8494 := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((auxDef_7744 ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  fld_1684 := 0
  alg_hom_fld_29 f := f.elim
  alg_hom_fld_26 f := f.elim
  fld_2353 _ := by
    convert aux_lem_17422
    exact Subsingleton.elim _ _
  aux_sym_9004 _ f := f.elim

private noncomputable def aux_sym_10733 (h : AuxNs41.mvpolyIdealLocalizationDef_6) (k : Type) [Field k] :
    (aux_decl_905 h).AuxNs353 k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  aux_sym_6678 := MvPolynomial.gradedAlgebra
  fld_630 := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  aux_sym_9511 d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  fld_1251 := by simp [aux_decl_905]
  fld_2237 _ := by simp [aux_decl_905]
  fld_1211 f := f.elim
  aux_sym_871 u v _ hu := by simpa [aux_decl_905] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, aux_mem_lem_2352 (aux_decl_905 h).coord a c⟩ :
        aux_sym_7565 (aux_decl_45 (RatFunc ℚ) ((aux_decl_905 h).den i)) (aux_decl_905 h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem aux_lem_11382 : auxDef_4229 := fun h ↦
  ⟨aux_decl_905 h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨aux_sym_10733 h k⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
