import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.WBaseArtinGaloisMem

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs1382.W
open UniformPoints2.W

theorem core_arithmetic_eq_lem_4136 (polynomial_rings_eq_lem_1706 : UniformPoints2.W.IsPolynomialRingsEqPred990) : UniformPoints2.W.IsPolynomialRingsEqPred160 := by
  unfold UniformPoints2.W.IsPolynomialRingsEqPred160 UniformPoints2.W.ArtinGaloisNs2734
  refine ⟨fun s => SchemesCurvesNs264 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : AbelianHeightsNs314 7 1 s (5 * s + 1) := AbelianHeightsNs314.cont_measurable_norm_eq_lem (by have := core_arithmetic_le_lem_340 (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (AbelianHeightsNs314.abs_le_lem_10 (k := 6) le_rfl (AbelianHeightsNs314.coreArithmeticDef_56 (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact artin_galois_eq_lem_6626 (abs_eq_lem_664 polynomial_rings_eq_lem_1706 n s) (core_arithmetic_le_lem_1754 le_rfl (by omega) le_rfl)
    · exact artin_galois_eq_lem_1030 (by omega)

end UniformPoints2.CoreArithmeticNs1382.W
