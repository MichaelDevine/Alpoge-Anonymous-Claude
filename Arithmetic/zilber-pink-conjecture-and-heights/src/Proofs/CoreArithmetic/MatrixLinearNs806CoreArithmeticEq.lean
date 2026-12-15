import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs806
theorem core_arithmetic_eq_lem_25120 (k : K) (m0 : MatrixLinearNs14) : F.MatrixLinearNs1582 := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end PureShimura.MatrixLinearNs806
