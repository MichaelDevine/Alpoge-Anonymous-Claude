import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart5
import Proofs.ArtinGalois.ArtinGaloisNs50SearchProcedure
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticComputable
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem CoreArithmeticNs3336.schemes_curves_prop_lem_950 {K : AlgClosureLoc10} {x : ArtinGaloisStruct642} {A B : SchemesCurvesNs602 K} (h : CoreArithmeticNs3336 x A) (k : CoreArithmeticNs3336 x B) :
    Isomorphic A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact schemes_curves_prop_lem_506 c c' (fun y => (h y).trans (k y).symm) z z'

theorem core_arithmetic_eq_lem_4278 : IsComputableExistsPred224 := artin_galois_eq_lem_426 core_arithmetic_eq_lem_12988

theorem core_arithmetic_eq_lem_2020 : IsArtinGaloisExistsPred530 := core_arithmetic_eq_lem_11866 core_arithmetic_eq_lem_4278

theorem core_arithmetic_eq_lem_2810 [Primcodable AlgebraicNumbers] (field : IsComputableEqPred28) (h : Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) :
    IsDiscrFinrankComputableExistsPred4 fun _ => b := core_arithmetic_eq_lem_5064 field core_arithmetic_eq_lem_4278 (.inr h) b

end CoreArithmeticNs2522
