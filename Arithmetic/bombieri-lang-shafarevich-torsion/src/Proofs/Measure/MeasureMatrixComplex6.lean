import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasureMatrixFinrank

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_8559 : AuxStruct12 → auxDef_4382 → auxDef_7704 := by
  intro C St n V _ _ _ G Z K
  obtain ⟨aux_sym_9003, -, -, -, -, h_step_46119, h_step_16214, -⟩ := C.AuxNs4719 n V G Z K
  obtain ⟨-, t2, aux_sym_9222, aux_sym_8421, -⟩ := C.aux_sym_753 n V G Z
  obtain ⟨r1, -, aux_sym_1252, -⟩ := C.D2 n V G Z
  have hN : K.aux_decl_536 K.P.N fun _ => G.N := aux_sym_9003 _ (aux_sym_8421 _ (by simp))
  have hh : K.aux_decl_536 K.P.h fun _ => G.h := aux_sym_9003 _ (aux_sym_8421 _ (by simp))
  have hL : K.aux_decl_536 K.P.L fun x => G.L (Z.g x) := aux_sym_9003 _ (aux_sym_8421 _ (by simp))
  have hΛ : K.aux_decl_536 K.P.Λ fun x => G.Λ (Z.g x) := aux_sym_9003 _ (aux_sym_8421 _ (by simp))
  refine AuxNs1805.aux_sym_216 C.aux_sym_8878 C.aux_sym_2249 C.aux_sym_6404 C.aux_sym_10280 hN hh hL hΛ
    (AuxNs1805.aux_lem_361 (h_step_16214 _ _ _ h_step_46119) AuxNs1805.aux_sym_256 fun x => (C.aux_sym_6404 n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.aux_sym_3103 x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (aux_sym_1252 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.aux_decl_536 X a → G.rep (K.ι (X s)) c y = G.complexDef_488 a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (aux_sym_9222 c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (aux_sym_9222 c hc y hy).2.2.2.1]

end aux_sym_7646.aux_sym_8701
