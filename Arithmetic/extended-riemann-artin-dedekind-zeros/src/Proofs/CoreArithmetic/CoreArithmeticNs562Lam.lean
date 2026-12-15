module
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def lam : towerBound → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * core_arithmetic_iff_lem_206 b (G.X k ω)

def top (j : ℕ) : towerBound → convexMeasureDef_696 D (G.M 0) := fun ω =>
  zmodDef_370 b (G.M 0) (lam G ω + G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω))

end AnalyticZeroFree.Field.CoreArithmeticNs562
