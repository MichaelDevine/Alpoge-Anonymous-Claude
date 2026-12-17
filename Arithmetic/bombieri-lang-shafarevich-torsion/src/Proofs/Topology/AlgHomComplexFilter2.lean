import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Polynomial.PolyLinearMapAlgHom

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_21024 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → nhdsCompactNormDef → auxDef_3803 → aux_decl_590 → integralPolyDetDef := by
  intro L D1 D2 aux_sym_753 _ aux_sym_8836 aux_sym_1637 n V _ _ _ G Z K
  obtain ⟨-, r2, aux_sym_1252, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, -⟩ := aux_sym_753 n V G Z
  have hs : ∀ x : Z.M, detDef_3 (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.aux_sym_5811 x)).1
  have aux_sym_10448 : ∀ s, eventuallyNhdsNormDef (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have aux_sym_9003 : ∀ a, eventuallyNhdsNormDef (G.complexDef_488 a) → K.aux_decl_536 (K.aux_decl_385 a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := AuxNs4719.aux_sym_1588 (f := fun u : Z.M → V => aux_sym_2804 G Z fun x => a x (u x)) (g := aux_sym_2804 G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (aux_sym_8836 n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.complexDef_488 a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact AuxNs4719.aux_lem_32395 (AuxNs4719.mk (fun s => r2 _ (AuxNs4719.ev (fun c y => G.complexDef_488 a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨AuxNs4719.aux_sym_387 (((t2 c w y m).1 a).1 h) ((aux_sym_1252 _ (aux_sym_10448 s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (aux_sym_1637 n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have aux_sym_1581 := aux_sym_8421 (fun _ => G.N) (by simp)
  have aux_sym_829 := aux_sym_8421 (fun x => G.L (Z.g x)) (by simp)
  have h_step_5747 := aux_sym_8421 (fun x => G.Λ (Z.g x)) (by simp)
  have aux_sym_5446 : K.aux_decl_536 K.P.N fun _ => G.N := aux_sym_9003 _ aux_sym_1581
  have aux_sym_6784 : K.aux_decl_536 K.P.T fun x => G.T (Z.g x) := AuxNs4719.add aux_sym_5446 (AuxNs4719.smul I (AuxNs4719.aux_sym_60 (aux_sym_9003 _ aux_sym_829) (aux_sym_9003 _ h_step_5747)))
  have h_step_47035 : K.aux_decl_536 K.P.σ fun x => G.σ (Z.g x) := AuxNs4719.aux_sym_473 aux_sym_6784
  refine ⟨aux_sym_9003, fun X a h => AuxNs4719.aux_lem_361 (AuxNs4719.aux_lem_32395 ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, h_step_47035, aux_sym_6784, fun X a f => AuxNs4719.aux_sym_5461 f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [AuxNs400.aux_sym_198, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, aux_sym_1581, aux_sym_5446⟩, ⟨_, aux_sym_829, aux_sym_9003 _ aux_sym_829⟩, ⟨_, h_step_5747, aux_sym_9003 _ h_step_5747⟩]
    | algebraMap r => exact ⟨_, t1 _ (AuxNs4719.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [AuxNs4719.aux_eq_lem_16047, (t2 c w y m).2.1]⟩), AuxNs4719.aux_sym_2745 r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := v
      exact ⟨_, t1 _ (AuxNs4719.ev (fun c y => G.complexDef_488 a c y + G.complexDef_488 b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 aux_sym_8407), AuxNs4719.aux_sym_5744 c y⟩), AuxNs4719.add a2 aux_sym_6691⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := v
      exact ⟨_, t1 _ (AuxNs4719.ev (fun c y => G.complexDef_488 a c y * G.complexDef_488 b c y) hs fun c w y m =>
        ⟨AuxNs4719.aux_sym_828 (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 aux_sym_8407), ((t2 c w y m).1 a).2.2 b⟩), AuxNs4719.mul a2 aux_sym_6691⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [h_step_47035 s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.aux_sym_6404 n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.aux_sym_6275 (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((aux_sym_1252 _ (aux_sym_10448 t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (aux_sym_5446 t), ((t2 c w' z k).1 fun _ => G.N).2.1, (aux_sym_9222 c w z k).2.2.1]
    refine AuxNs4719.aux_sym_8482 c s y (d s) ?_
    rw [e _ y m, d, d]
    exact AuxNs4719.aux_sym_115 (fun j => ((L.aux_sym_8878 n V G).2.2.2.2.2.2.1 j).imp id And.left) (((aux_sym_1252 _ (aux_sym_10448 s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end aux_sym_7646.aux_sym_8701
