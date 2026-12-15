import Proofs.CoreArithmetic.CoreArithmeticNs3994CoreArithmeticEq

set_option autoImplicit false
namespace CoreArithmeticNs3994
open PureShimuraBounds PureShimuraBounds.J CoreArithmeticNs2164
theorem core_arithmetic_eq_lem_18210 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) {P : Prop} (k : ∀ F, ArtinGaloisStruct214 F → PolynomialRingsNs1402.CardNcardAbsStruct2 F → P) : P :=
  have o : SchemesCurvesNs36 := ⟨h⟩
  (artin_galois_exists_lem_848 (core_arithmetic_eq_lem_1306 o)).elim fun S n => use 14 fun F e g l => k (IsCombinatoricsGraphLePred60^[900] F)
    ⟨⟨matrix_linear_eq_lem_1810.at g l 900, core_arithmetic_le_lem_1236 e 900⟩, core_arithmetic_eq_lem_1306 o, (core_arithmetic_eq_lem_22376 o).at g l 900, (core_arithmetic_eq_lem_23368 o S n).at g l 900, (core_arithmetic_eq_lem_10132 o S n).at g l 900⟩
    ((core_arithmetic_eq_lem_17652 o).at g l 900)
end CoreArithmeticNs3994
