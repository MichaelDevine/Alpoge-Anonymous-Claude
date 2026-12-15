import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314
variable [Sc] {S : CoreArithmeticNs2664} {i n : ℕ} {a : ℝ}
instance h_step_hyp_4974 {b : ℕ → ℝ} [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun X => X * n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b (HMul.hMul n)) i := core_arithmetic_eq_lem_21030 (v := fun X => X * n) fun X => (mul_comm n X).le
instance h_step_hyp_53302 {b : ℕ → ℝ} [AbelianHeightsNs314 S (MatrixLinearNs1132 b fun X => X + n) i] : AbelianHeightsNs314 S (MatrixLinearNs1132 b (HAdd.hAdd n)) i := core_arithmetic_eq_lem_21030 (v := fun X => X + n) fun X => (add_comm n X).le
instance h_step_hyp_4016 {b : ℝ → ℝ} [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun X => X * a) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b (HMul.hMul a)) i := core_arithmetic_eq_lem_20762 (g := fun X => X * a) fun X => mul_comm a X
instance h_step_hyp_12410 {b : ℝ → ℝ} [AbelianHeightsNs314 S (CombinatoricsGraphNs8 b fun X => X + a) i] : AbelianHeightsNs314 S (CombinatoricsGraphNs8 b (HAdd.hAdd a)) i := core_arithmetic_eq_lem_20762 (g := fun X => X + a) fun X => add_comm a X
end PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314
