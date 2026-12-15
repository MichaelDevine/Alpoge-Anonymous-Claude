import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956

namespace CoreArithmeticNs3996

theorem core_arithmetic_le_lem_6318 (q t : ℕ) :
    CoreArithmeticNs156.wittSubspaceDef_768 q ≤ coreArithmeticDef_1816 q t ∧ wittSubspaceDef_336 q t ≤ coreArithmeticDef_1816 q t ∧ 20 ≤ coreArithmeticDef_1816 q t := by
  have hs : CoreArithmeticNs156.wittSubspaceDef_768 q = 7 * q + 40 := by
    simp only [CoreArithmeticNs156.wittSubspaceDef_768, CoreArithmeticNs156.wittSubspaceDef_688, CoreArithmeticNs156.wittSubspaceDef_62, CoreArithmeticNs156.wittSubspaceDef_584]; ring
  have hl : coreArithmeticDef_1816 q t = 6 * (t + 1) * (q + 1) * (CoreArithmeticNs156.wittSubspaceDef_768 q + 1) := rfl
  rw [hl, wittSubspaceDef_336, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end CoreArithmeticNs3996

theorem core_arithmetic_eq_lem_19278 : CoreArithmeticNs3996 := by
  intro d q t _ hm hκ
  obtain ⟨polynomial_rings_eq_lem_5442, h_sum_eq_hyp_28, h_log_le_hyp_884⟩ := CoreArithmeticNs3996.core_arithmetic_le_lem_6318 q t
  have e : polynomialRingsDef_208 d q t = IsCardLePred44 d q (wittSubspaceDef_336 q t) (CoreArithmeticNs156.wittSubspaceDef_768 q) (coreArithmeticDef_1816 q t) (coreArithmeticDef_2128 q t)
      (coreArithmeticDef_1082 q t) := rfl
  have mvpolyPolyMvpolyDef_202 : coreArithmeticDef_1282 d q t = d + q + coreArithmeticDef_1816 q t := rfl
  rw [e]
  generalize coreArithmeticDef_1282 d q t = y at hm hκ mvpolyPolyMvpolyDef_202 ⊢
  generalize coreArithmeticDef_1082 q t = κ at hκ ⊢
  generalize coreArithmeticDef_2128 q t = m at hm ⊢
  generalize coreArithmeticDef_1816 q t = l at polynomial_rings_eq_lem_5442 h_sum_eq_hyp_28 h_log_le_hyp_884 mvpolyPolyMvpolyDef_202 ⊢
  generalize wittSubspaceDef_336 q t = r at h_sum_eq_hyp_28 ⊢
  generalize CoreArithmeticNs156.wittSubspaceDef_768 q = s at polynomial_rings_eq_lem_5442 ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @core_arithmetic_eq_lem_1576 0 y hy
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  have Y : Below 0 y 0 y := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have L : Below 0 y 0 l := Y.core_arithmetic_le_lem_78 (by omega)
  have D : Below 0 y 0 d := Y.core_arithmetic_le_lem_78 (by omega)
  have Q : Below 0 y 0 q := Y.core_arithmetic_le_lem_78 (by omega)
  have S : Below 0 y 0 s := Y.core_arithmetic_le_lem_78 (by omega)
  have R : Below 0 y 0 r := Y.core_arithmetic_le_lem_78 (by omega)
  have M : Below 0 y 6 m := core_arithmetic_le_lem_2822 (by omega)
  have MatrixLinearNs328 := M.add (n₀ 1)
  have T := (n₀ 8).mul (MatrixLinearNs328.pow 2)
  have K' := ((n₀ 4).mul Q).mul MatrixLinearNs328
  have C := MatrixLinearNs328.mul (((n₀ 2).mul T).mul (L.add S))
  have G : Below 0 y 14 (wittSubspaceDef_852 s l m) :=
    ((T.mul L).core_arithmetic_le_lem_78 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : Below 0 y 16 (wittSubspaceDef_772 q s l m) := (K'.mul G).mono (by decide)
  have E : Below 1 y 42 (wittSubspaceDef_772 q s l m + κ + 1) := by
    have E' : Below 1 y 42 (wittSubspaceDef_772 q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : Below 1 y 44 (absDef_218 d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).core_arithmetic_eq_lem_310 (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : Below 0 y 22 (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
