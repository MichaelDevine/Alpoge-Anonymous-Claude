import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12
import Proofs.PolynomialRings.CoreArithmeticNs768PolynomialRings154
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs768

theorem core_arithmetic_eq_lem_11928 : UniformBounds.IsArtinGaloisEqPred1672 := fun val_abs_ne_zero_lem_4 sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg mvpolyPolyDef_504 val_iff_lem_160 sj lo c r gt =>
  abs_exists_lem_148 φ sj c val_abs_ne_zero_lem_4 sub down lift fg mvpolyPolyDef_504 val_iff_lem_160 lo r gt
theorem core_arithmetic_eq_lem_4070 : UniformBounds.IsArtinGaloisEqPred324 := by
  intro sub abs_exists_lem_148 k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ mvpolyPolyIdealDef_142 gt
  obtain ⟨-, n, w, -, -, -, logFinPlaceDef, -⟩ := id gt
  obtain ⟨u, y, bu, val_iff_lem_160⟩ := polynomial_rings_exists_lem_212 φ sj c lo tr ht mvpolyPolyIdealDef_142 logFinPlaceDef
  exact abs_exists_lem_148 k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu val_iff_lem_160 sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end UniformBounds.CoreArithmeticNs768
