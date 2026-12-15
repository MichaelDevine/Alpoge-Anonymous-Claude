import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.MatrixLinear.CoreArithmeticNs3724FinrankExistsSubmodule
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3724

theorem core_arithmetic_eq_lem_25148 : UniformBounds.IsFinrankSubmoduleFrequentlyPred := fun _ _ _ _ _ _ U d h hd => ⟨finrank_exists_of_submodule_lem_6 U d h hd, fun _ => (finrank_exists_of_submodule_lem_6 U d h hd).elim fun _ w => matrix_linear_frequently_lem_8 w⟩

end UniformBounds.CoreArithmeticNs3724
