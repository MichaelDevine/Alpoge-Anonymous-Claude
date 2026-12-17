module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberField82

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1486
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lt_lem_623 (E : AuxNs3964 L) : (0 : ℝ) < E.A := by
  have hβ := E.g.fld_2271
  have aux_sym_5944 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ aux_sym_5944).le]
  exact mul_pos hβ aux_sym_5944

theorem aux_lem_11984 (E : AuxNs3964 L) (F : E.AuxNs6642) : E.AuxNs2627 F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.fld_1701, F.m_le_n, F.fld_90, AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold AuxNs3964.algHomDef_114
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (aux_lt_lem_623 E)).2 (F.fld_1136 k))
    · exact zero_le_one
  · intro τ j k
    unfold AuxNs3964.algHomDef_114
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k)) (aux_lt_lem_623 E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold AuxNs3964.algHomDef_114
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem ne_of_nnreal_lem_3 (E : AuxNs3964 L) (F : E.AuxNs6642) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    aux_sym_34 (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω)) (F.aux_sym_4159 w) := by
  obtain ⟨-, -, h_step_6856, -⟩ := aux_lem_6457 F
  have hc := aux_lem_11984 E F
  have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.aux_sym_7415, E.fld_2971, hc.2.2.2.1⟩
  refine aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, aux_sym_10020.nnreal_eq_zero_lem_2]
    exact AuxNs423.aux_sym_10174 _
  · refine AuxNs5947.of_nnreal_lem_478 ?_ (w i)
    refine (E.ℛ.fix (E.aux_sym_10502 F.X (F.aux_sym_2741 i)) hT F.adm (h_step_6856 i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.aux_sym_2741 i ω = F.aux_sym_2741 i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : aux_sym_8728 E.w.D F.q) (b : aux_sym_8728 E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end aux_sym_10207.AuxNs3964.AuxNs1486

end
