import Proofs.CoreArithmetic.Subspace2CoreArithmetic2436
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart12

namespace Arithmetic2.Roth.Subspace2

noncomputable def computableDef_46 (N M : ℕ) : ℕ :=
  coreArithmeticDef_2100 (coreArithmeticDef_2168 (kappa40 coreArithmeticDef_1266) IsFinPlaceLePred2) abelianHeightsDef_574 N M

private theorem core_arithmetic_eq_of_computable_lem_18 :
    Computable fun q : ℕ × ℕ × ℕ => coreArithmeticDef_2168 (kappa40 coreArithmeticDef_1266) IsFinPlaceLePred2 q.1 q.2.1 q.2.2 :=
  (computable_eq_lem_144 _ IsFinPlaceLePred2 (computable_eq_lem_748 _ combinatorics_graph_eq_of_computable_lem_16)
    computable_eq_lem_558).of_eq fun _ => rfl

private theorem computable_eq_lem_158 : Computable fun q : ℕ × ℕ => abelianHeightsDef_574 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [abelianHeightsDef_574]; ring

theorem core_arithmetic_prop_lem_3438 :
    SkolemZerosPeriodic skolemPeriod
      (sumDef_236 (coreArithmeticDef_2168 (kappa40 coreArithmeticDef_1266) IsFinPlaceLePred2) abelianHeightsDef_574) :=
  core_arithmetic_eq_lem_5424 _ _ core_arithmetic_eq_lem_24218 core_arithmetic_eq_lem_14702

theorem computable_eq_lem_750 : SkolemBound computableDef_46 :=
  core_arithmetic_eq_lem_3712 _ _ core_arithmetic_eq_lem_24218 core_arithmetic_eq_lem_14702

theorem computable_eq_lem_1026 : Computable₂ computableDef_46 :=
  (computable_eq_lem_1292 _ _ core_arithmetic_eq_of_computable_lem_18 computable_eq_lem_158).2.2

theorem core_arithmetic_eq_lem_2842 : IsComputableExistsPred6 :=
  ⟨computableDef_46, computable_eq_lem_1026, computable_eq_lem_750⟩

theorem core_arithmetic_eq_lem_16648 : SkolemDecidable :=
  computable_eq_lem_780 core_arithmetic_eq_lem_16404 _ computable_eq_lem_1026 computable_eq_lem_750

theorem core_arithmetic_eq_lem_2814 : SkolemZeroSet := by
  have hc := computable_eq_lem_1292 _ _ core_arithmetic_eq_of_computable_lem_18 computable_eq_lem_158
  exact core_arithmetic_eq_lem_24220 core_arithmetic_eq_lem_16404 _ _ hc.1 hc.2.1 core_arithmetic_prop_lem_3438

end Arithmetic2.Roth.Subspace2
