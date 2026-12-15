import Proofs.ArtinGalois.ArtinGaloisNs2208AbsSumEq

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2208
theorem sumDef_528 : UniformBounds.IsSumIffPred26 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨ext h, fun _ h => coeff_abs_eq_zero_lem h⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ h _ _ u c => sum_iff_lem_44 g h u c⟩
end UniformBounds.ArtinGaloisNs2208
