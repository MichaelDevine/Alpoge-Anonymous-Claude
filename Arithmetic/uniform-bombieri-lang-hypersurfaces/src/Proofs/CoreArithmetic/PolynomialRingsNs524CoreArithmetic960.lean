module
public import Proofs.AbelianHeights.PolynomialRingsNs524SumNeZero

@[expose] public section

namespace Corollaries.PolynomialRingsNs524

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def coreArithmeticDef_960 (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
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

private lemma core_arithmetic_prop_lem_1556 (D : Derivation E A A) (a : A) :
    (coreArithmeticDef_960 (L := L) D a).fst = algebraMap A L a := by
  simp [coreArithmeticDef_960]

private lemma core_arithmetic_prop_lem_358 (D : Derivation E A A) (a : A) :
    (coreArithmeticDef_960 (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [coreArithmeticDef_960, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def coreArithmeticDef_2302 (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := coreArithmeticDef_960 D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [core_arithmetic_prop_lem_1556]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma core_arithmetic_prop_lem_726 (D : Derivation E A A) (a : A) :
    coreArithmeticDef_2302 (L := L) D (algebraMap A L a) = coreArithmeticDef_960 D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma core_arithmetic_eq_lem_21618 (D : Derivation E A A) (z : L) :
    (coreArithmeticDef_2302 D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (coreArithmeticDef_2302 D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [core_arithmetic_prop_lem_726, core_arithmetic_prop_lem_1556]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def coreArithmeticDef_2016 (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (coreArithmeticDef_2302 D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          core_arithmetic_prop_lem_726, snd_mul, core_arithmetic_eq_lem_21618]
        simp [core_arithmetic_prop_lem_1556, core_arithmetic_prop_lem_358, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [core_arithmetic_eq_lem_21618, add_comm, mul_comm]

theorem core_arithmetic_eq_lem_842 : IsAbelianHeightsExistsPred76 := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨coreArithmeticDef_2016 D, fun a ↦ ?_⟩
  change (coreArithmeticDef_2302 D (algebraMap A L a)).snd = _
  rw [core_arithmetic_prop_lem_726, core_arithmetic_prop_lem_358]

end Corollaries.PolynomialRingsNs524
