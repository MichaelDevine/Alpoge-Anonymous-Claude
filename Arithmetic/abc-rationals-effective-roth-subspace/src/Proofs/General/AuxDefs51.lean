import Proofs.NumberField.NumberFieldMvpolyPoly107
import Proofs.NumberField.NumberFieldPlaceMvpoly121
import Proofs.Norm.TraceNorm2

namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167 aux_sym_5167.V aux_sym_9190.AuxNs896 aux_sym_5167.V.aux_sym_7037

structure AuxStruct37 : Prop where
  aux_sym_2194 : matrixDef_112
  aux_sym_900 : matrixSumDef_14
  choice : auxDef_3755
  sections : auxDef_2171
  model : auxDef_1115
  gate : auxDef_8041

theorem aux_lem_3046 (s : AuxStruct37) (span : aux_sym_5760.wittPrimeDef_15) (bounded : AuxNs3435)
    (aux_sym_8186 : auxDef_8382)
    (aux : wittMvpolyPrimeDef_41) (h_step_53515 : AuxNs4966) (tensor : AuxNs4217) {a : ℕ}
    (point : numberFieldMvpolyFinsetDef_5 a (aux_sym_217 a 6)) (formula : numberFieldPlaceFinrankDef_51 a (aux_sym_217 a 7)) :
        AuxNs5983 (aux_sym_217 a 8) (mvpolyCardSumDef a) :=
  fun _ h => s.gate aux_sym_8186 (s.choice s.aux_sym_2194 s.aux_sym_900)
      (s.sections span s.aux_sym_900 aux h_step_53515 tensor) a _ _
    (aux_lem_27591 aux_sym_8186 h) (s.model bounded aux_sym_8186 a _ _ (aux_lem_27591 aux_sym_8186 fun _ => le_rfl) point) formula

structure AuxStruct254 : Prop where
  integer : auxDef_3826
  aux_sym_2624 : AuxNs3470
  simple : AuxNs6170
  aux_sym_10313 : polyPowerSeriesEvalDef
  relation : AuxNs3559
  height : AuxNs4665
  mono : matrixDef_47
  aux_sym_5318 : AuxNs2744
  aux_sym_2690 : mvpolyMatrixAevalDef_5
  step : AuxNs6565
  aux_sym_7831 : AuxNs4548
  bound : auxDef_11406

theorem aux_lem_13400 (s : AuxStruct254) (aux_sym_8186 : auxDef_8382) (gate : ∀ a, mvpolyCardSumDef a (aux_sym_217 a 8))
    (symbols : AuxNs276)
    (hD : aux_sym_8528.AuxNs3049 aux_sym_8528.AuxNs3049.auxDef_12750) (aux_sym_5944 : aux_sym_8528.numberFieldFinrankLogDef_69
        aux_sym_8528.auxDef_3428) (hM : aux_sym_8528.auxDef_6122) :
    (∀ d n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (aux_decl_858 d n)) ∧ aux_sym_4157.auxDef_1039 :=
  have main := s.aux_sym_7831 hD aux_sym_5944 hM (s.step s.simple
    (s.aux_sym_5318 s.aux_sym_10313 s.relation) s.aux_sym_2690 s.height s.mono symbols (s.aux_sym_2624 aux_sym_8186 s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end aux_sym_4781.aux_sym_9190.AuxNs4048
