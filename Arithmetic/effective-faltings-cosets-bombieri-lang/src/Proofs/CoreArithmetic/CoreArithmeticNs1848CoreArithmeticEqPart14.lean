import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 TensorLiouvilleTellNs

theorem core_arithmetic_eq_lem_4650 : IsCoreArithmeticEqPred784 := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_eq_lem_13762
  have s := Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884
  have t := Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_962
  have h₃ := hA.abs_le_lem_2052 3
  have pole : ArtinGaloisValuesNs6 (jump^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.card_le_lem_860 s.level _ _ _ _ (core_arithmetic_prop_lem_648 hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (core_arithmetic_eq_lem_6000 t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, artin_galois_le_lem_2234⟩ := (core_arithmetic_eq_lem_1850 (core_arithmetic_eq_lem_15268 hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, jump (jump^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' jump 3 A]
    exact hG' b
  exact t.tower s.mono _ _ (h₃.core_arithmetic_le_lem_572 (0 + 1) fun b => (h₃.core_arithmetic_le_lem_926 (by norm_num) b).trans (top b)) la va cf
    le pole artin_galois_le_lem_2234

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
