import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace CoreArithmeticNs1824

def coreArithmeticDef_2432 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue ArtinGaloisStruct462 ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (core_arithmetic_eq_lem_15176 x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem core_arithmetic_eq_lem_2626 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : ArtinGaloisStruct462) : coreArithmeticDef_2432 v core_arithmetic_eq_lem_15176 s hs x = v x ^ s := rfl

end CoreArithmeticNs1824

theorem CoreArithmeticNs1824 : IsMvpolyPolyEqZeroPred44 := by
  intro F _ _ _ v l hA
  obtain ⟨core_arithmetic_eq_lem_15176, t, ht, h_step_hyp_914⟩ := hA
  refine ⟨CoreArithmeticNs1824.coreArithmeticDef_2432 v core_arithmetic_eq_lem_15176 t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [CoreArithmeticNs1824.core_arithmetic_eq_lem_2626, h_step_hyp_914 a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [CoreArithmeticNs1824.core_arithmetic_eq_lem_2626]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end Arithmetic2.Parshin.WittSubspaceNs2
