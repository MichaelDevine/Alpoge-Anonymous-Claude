import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_18988 (hE : CoreArithmeticNs1412) (hR : MvpolyPolyFinrankStruct48) (hF : MvpolyPolyStruct228) : MvpolyPolyExpStruct := by
  intro F _ _ q r K G H a b hr hG hH hc hb core_arithmetic_eq_lem_15176 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb core_arithmetic_eq_lem_15176 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
