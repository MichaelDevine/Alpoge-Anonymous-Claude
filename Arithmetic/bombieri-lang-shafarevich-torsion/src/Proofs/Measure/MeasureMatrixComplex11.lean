import Proofs.Measure.MeasureMatrixComplex12

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
open aux_sym_5465

theorem aux_lem_26358 : AuxStruct12 → normDef_34 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ aux_sym_5952
  have aux_sym_10448 : ∀ l, detDef_3 (c l) := fun l => ((H.D1 n Z).1 _ (hp.aux_sym_5811 l)).1
  have t1 : ∀ l, AuxNs147 (A l) (aux_sym_341 V (χ l)) := fun l => aux_lem_30729 (hp.test l)
  have aux_sym_7125 : ∀ l, AuxNs147 (A l) (aux_sym_3558 G (χ l)) := fun l => aux_lem_20772 (hp.test l)
  choose C0 p0 h0 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (aux_sym_7125 l) (t1 l)
  choose aux_sym_2246 p2 h2 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (t1 l) (aux_sym_7125 l)
  have tm := fun k => aux_lem_3325 H G hκ (aux_decl_401 k)
  choose aux_sym_2679 n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose aux_sym_8729 n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose aux_sym_5471 aux_sym_6544 e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => aux_eq_lem_2387 H K (aux_sym_10448 l) (hp.sub l) (hp.test l) (t1 l) (aux_lem_3363 (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + aux_sym_2246 l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.aux_sym_3065.2 n V G κ hκ
    have e : ∀ l, K.d (aux_sym_2679 k l u) - aux_sym_2679 k l (K.d u) = (aux_sym_8729 k l + aux_sym_5471 k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        aux_eq_lem_11954 (F := fun f => G.aux_sym_6275 (integralNormDef_2 κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => integralNormDef_2 κ (1 / ((k : ℝ) + 1)) (G.aux_sym_6275 f))
          (h5 _ (aux_decl_401 k) _ _ (aux_lem_16171 H K (aux_sym_10448 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        aux_eq_lem_15145 H K (aux_sym_10448 l) (hp.sub l) (hp.test l) (aux_lem_3363 (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [aux_sym_6057 K aux_sym_5952 (e0 k), aux_sym_6057 K aux_sym_5952 (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (aux_sym_6544 k l)) u
  · obtain ⟨C, aux_sym_10106⟩ := (H.E6 n V G κ hκ).2 _ (aux_decl_401 k)
    choose aux_sym_5185 aux_sym_1186 aux_sym_7858 using fun l => h0 l _ _ (abs_nonneg C) (aux_lem_28733 (G := G) H (aux_lem_3363 (tm k)) fun A f hf => (aux_sym_10106 A f hf).1)
    refine ⟨‖∑ l, (aux_sym_5185 l + aux_sym_8729 k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (aux_sym_2679 k l u) = (aux_sym_5185 l + aux_sym_8729 k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, aux_sym_7858, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [aux_sym_6057 K aux_sym_5952 (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end aux_sym_7646.aux_sym_8701
