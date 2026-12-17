module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation24

@[expose] public section

namespace AuxNs3019.AuxNs1621

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def derivationRingHomAlgHomDef_6 (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
  toFun a := inl (algebraMap A L a) + inr (algebraMap A L (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul, add_zero]
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, op_smul_eq_smul, zero_add, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add, add_zero,
      zero_add]

private lemma alg_hom_eq_of_derivation_lem_17 (D : Derivation E A A) (a : A) :
    (derivationRingHomAlgHomDef_6 (L := L) D a).fst = algebraMap A L a := by
  simp [derivationRingHomAlgHomDef_6]

private lemma alg_hom_eq_of_derivation_lem_3 (D : Derivation E A A) (a : A) :
    (derivationRingHomAlgHomDef_6 (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [derivationRingHomAlgHomDef_6, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def derivationLocalizationRingHomDef (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := derivationRingHomAlgHomDef_6 D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [alg_hom_eq_of_derivation_lem_17]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma alg_hom_eq_of_derivation_lem_8 (D : Derivation E A A) (a : A) :
    derivationLocalizationRingHomDef (L := L) D (algebraMap A L a) = derivationRingHomAlgHomDef_6 D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma aux_sym_9293 (D : Derivation E A A) (z : L) :
    (derivationLocalizationRingHomDef D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (derivationLocalizationRingHomDef D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [alg_hom_eq_of_derivation_lem_8, alg_hom_eq_of_derivation_lem_17]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def derivationDef_95 (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (derivationLocalizationRingHomDef D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          alg_hom_eq_of_derivation_lem_8, snd_mul, aux_sym_9293]
        simp [alg_hom_eq_of_derivation_lem_17, alg_hom_eq_of_derivation_lem_3, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [aux_sym_9293, add_comm, mul_comm]

theorem aux_lem_1259 : derivationAlgHomDef_10 := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨derivationDef_95 D, fun a ↦ ?_⟩
  change (derivationLocalizationRingHomDef D (algebraMap A L a)).snd = _
  rw [alg_hom_eq_of_derivation_lem_8, alg_hom_eq_of_derivation_lem_3]

end AuxNs3019.AuxNs1621
