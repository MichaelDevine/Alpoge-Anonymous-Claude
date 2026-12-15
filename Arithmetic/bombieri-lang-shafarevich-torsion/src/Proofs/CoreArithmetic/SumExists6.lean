import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.CoreArithmetic.CoreArithmeticNs82SumProd16
set_option autoImplicit false

theorem CanonicalHeights.P.sum_exists_lem_6 : CanonicalHeights.IsPolyCoeffNatDegNeZeroPred8 := fun _ _ _ _ _ L _ _ _ _ c sum_le_lem_288 g normDef_18 hn cg =>
  CanonicalHeights.P.CoreArithmeticNs82.ideal_exists_of_prime_lem sum_le_lem_288 (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 normDef_18 hn cg
