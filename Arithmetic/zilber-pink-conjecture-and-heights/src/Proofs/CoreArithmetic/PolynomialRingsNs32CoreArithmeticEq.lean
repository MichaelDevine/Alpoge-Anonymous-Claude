import Proofs.WittSubspace.PolynomialRingsNs32PolynomialRingsStruct136

namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open ConstantTuple

theorem core_arithmetic_eq_lem_8072 : PolynomialRingsStruct136 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
