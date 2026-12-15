import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmetic3136
import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmetic1448
import Proofs.ArtinGalois.AbelianHeightsArtinGalois1774
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart43
import Proofs.ArtinGalois.NeronFinrankLePred24
import Proofs.SchemesCurves.NeronSchemesCurves76
import Proofs.SchemesCurves.NeronSchemesCurvesInj
import Proofs.AbelianHeights.NeronCoreArithmeticLe

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron

theorem core_arithmetic_eq_lem_14846 : IsFinrankEqPred22 := (core_arithmetic_eq_lem_8488 core_arithmetic_prop_lem_3136 core_arithmetic_prop_lem_1448 core_arithmetic_le_lem_4 core_arithmetic_le_lem_6824).1

theorem core_arithmetic_eq_lem_23942 : CoreArithmeticNs1160 fun g n d => ack 28 (g + n + d + 5) :=
  (core_arithmetic_eq_lem_8488 core_arithmetic_prop_lem_3136 core_arithmetic_prop_lem_1448 core_arithmetic_le_lem_4 core_arithmetic_le_lem_6824).2.1

theorem core_arithmetic_eq_lem_22822 : IsSchemesCurvesExistsPred18 fun g n d => ack 28 (g + n + d + 5) :=
  (core_arithmetic_eq_lem_8488 core_arithmetic_prop_lem_3136 core_arithmetic_prop_lem_1448 core_arithmetic_le_lem_4 core_arithmetic_le_lem_6824).2.2

theorem core_arithmetic_eq_lem_16622 : IsFinrankLePred24 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  abelian_heights_eq_lem_1350 core_arithmetic_eq_lem_19230 val_iff_lem_360 core_arithmetic_eq_lem_7962 _ _ _ m _
    (fun x hx => schemes_curves_eq_lem_956 K A x hx.isIntegral) hm (core_arithmetic_eq_lem_23942 n K A hA S hS m hm)

theorem core_arithmetic_eq_lem_17024 : ArtinGaloisNs2320 := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := prime_spectrum_exists_lem g
  obtain ⟨m, hm, -⟩ := core_arithmetic_eq_lem_23558 K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => schemes_curves_eq_lem_962 K L a A⟩

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
