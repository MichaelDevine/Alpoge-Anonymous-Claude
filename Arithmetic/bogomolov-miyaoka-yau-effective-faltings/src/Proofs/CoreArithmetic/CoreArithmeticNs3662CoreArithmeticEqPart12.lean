import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

theorem core_arithmetic_eq_lem_22852 : IsArtinGaloisEqPred1956 := by
  intro k _ hk hc
  refine ⟨hk, hc, RatFunc.X, RatFunc.transcendental_X, ?_⟩
  have : FunctionField k (RatFunc k) := Module.Finite.self (RatFunc k)
  exact FunctionField.FiniteDimensional.adjoin_X

end Arithmetic2.CoreArithmeticNs3662
