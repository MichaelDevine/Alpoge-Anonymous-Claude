import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasurableMeasureIntegral

namespace aux_sym_7646.aux_sym_8701
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem aux_lem_11319 : AuxStruct12 → integralDetComplexDef_2 := by
  intro C n V _ _ _ G Z K Ω h_step_54887
  have ev : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => detComplexDef_3 Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.aux_sym_753 n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have aux_sym_10448 : eventuallyNhdsNormDef (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := h_step_54887 x
    obtain ⟨O, hO, h_step_54488, h_step_53953⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, AuxNs5476.aux_decl_368 ((C.aux_sym_2105 _ _ _ O h_step_54488 fun z q => (hO z q).differentiableWithinAt).contDiffAt (h_step_54488.mem_nhds h_step_53953))
      (ev c h _ (c.map_source m))⟩
  have op := C.AuxNs4719 n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ aux_sym_10448
  have loc : ∀ x : Z.M, G.sumDef_89 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.auxDef_4781 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.AuxNs3873 n Z _ _ x (Z.aux_sym_5811 x) (Z.aux_sym_5811 x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω h_step_54887).self_of_nhds
    have e := ev _ (Z.aux_sym_5811 x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [aux_sym_874, AuxNs5476.aux_decl_204 h e, AuxNs5476.aux_decl_204 h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.aux_sym_8878 n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [aux_decl_11, AuxNs5476.aux_decl_24 h e, smul_zero, map_zero]
  have aux_sym_6521 := fun x => (C.aux_sym_2249 n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), AuxNs5476.aux_sym_2804 ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.aux_sym_5811 x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (aux_sym_6521 x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := AuxNs5476.aux_sym_7793 V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, aux_sym_6521 x]; simp [aux_sym_118])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.aux_sym_4746 n).2.1 _ (Z.pos x)).2.1).trans (AuxNs5476.aux_sym_273 G.q G.aux_sym_2998 _ _)

end aux_sym_7646.aux_sym_8701
