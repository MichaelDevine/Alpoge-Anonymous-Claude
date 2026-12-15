module

public import Proofs.CoreArithmetic.ZModSumZmodZmod
public import Proofs.CoreArithmetic.ZModZmodEqCoprime


@[expose] public section

namespace ZMod

private noncomputable def zmodCoprimeDef {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma zmod_eq_of_coprime_lem_4 {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((zmodCoprimeDef hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [zmodCoprimeDef, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma zmod_eq_of_coprime_lem_12 {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((zmodCoprimeDef hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [zmodCoprimeDef, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma zmod_eq_of_coprime_lem_8 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := zmod_eq_of_coprime_lem_6 hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem zmod_eq_of_coprime_lem_14 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    sumZmodZmodDef_6 (m * n) h k =
      sumZmodZmodDef_6 m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        sumZmodZmodDef_6 n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [sumZmodZmodDef_6, sumZmodZmodDef_6, sumZmodZmodDef_6, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (zmodCoprimeDef hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [zmod_eq_of_coprime_lem_8 hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    zmod_eq_of_coprime_lem_4, zmod_eq_of_coprime_lem_4, zmod_eq_of_coprime_lem_12,
    zmod_eq_of_coprime_lem_12]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
