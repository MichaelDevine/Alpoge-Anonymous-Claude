import Proofs.Measure.MeasureMatrixComplex12

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
open aux_sym_5465

theorem aux_lem_12741 : AuxStruct12 → normDef_22 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ aux_sym_5952
  have aux_sym_10448 : ∀ l, detDef_3 (c l) := fun l => ((H.D1 n Z).1 _ (hp.aux_sym_5811 l)).1
  have t1 : ∀ l, AuxNs147 (A l) (aux_sym_341 V (χ l)) := fun l => aux_lem_30729 (hp.test l)
  have aux_sym_7125 : ∀ l, AuxNs147 (A l) (aux_sym_3558 G (χ l)) := fun l => aux_lem_20772 (hp.test l)
  choose C0 p0 h0 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, aux_sym_6198, ac⟩ := (H.AuxNs4719 n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.aux_sym_753 n V G Z).2.1 (c l) (aux_sym_10448 l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.aux_sym_8961.2 n (V →L[ℂ] V) (A l) (c l).target (G.complexDef_488 a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 aux_sym_6198).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (aux_lem_24197 (aux_sym_7125 l) (tβ l).2.1).1 (t1 l)
  choose aux_sym_2246 p2 h2 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (aux_sym_7125 l) (aux_lem_24197 (t1 l) (tβ l).2.1).2
  choose C aux_sym_10106 using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + aux_sym_2246 l * 1), fun k u => ?_⟩
  have tm := aux_lem_3325 H G hκ (aux_decl_401 k)
  have aux_sym_10106 := fun l => aux_sym_10106 l _ (aux_decl_401 k)
  have aux_sym_5952 := @aux_sym_6057 _ _ _ _ _ _ K _ _ _ _ _ aux_sym_5952 k
  generalize (integralNormDef_2 κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm aux_sym_10106 aux_sym_5952
  have lF : ∀ l, aux_sym_9993 fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, aux_sym_10785⟩ := tm _ _ (aux_lem_1845 (tβ l) hf.2.1)
    refine ⟨⟨_, aux_lem_28076 (aux_lem_1845 (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', aux_sym_10785 _ _ t (aux_lem_1845 (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose aux_sym_2679 n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose aux_sym_8729 n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose aux_sym_5471 aux_sym_6544 e2 using fun l => h2 l _ 1 zero_le_one tm
  choose aux_sym_5185 aux_sym_1186 aux_sym_7858 using fun l => h0 l _ _ (abs_nonneg (C l)) (aux_lem_28733 (G := G) H (lF l) (aux_sym_10106 l))
  have sp : ∀ l α, aux_decl_588 G (c l) α (fun f y => β l y (M f y)) (aux_sym_341 V (χ l)) (K.ι u) =
      aux_decl_588 G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (aux_sym_341 V (χ l)) (K.ι u) +
        aux_decl_588 G (c l) α (fun f => M fun z => β l z (f z)) (aux_sym_341 V (χ l)) (K.ι u) := fun l α =>
    aux_eq_lem_15189 (funext fun y => (sub_add_cancel _ _).symm)
  have aux_sym_1323 : ∀ l, K.ι (b (aux_sym_2679 l u)) = aux_decl_588 G (c l) (aux_sym_341 V (χ l)) (fun f y => β l y (M f y)) (aux_sym_341 V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold aux_decl_588 AuxNs3443.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (auxDef_3953 (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (aux_sym_10448 l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (auxDef_3953 (c l) (c l x)) * β l (c l x) = a x * G.Γ (auxDef_3953 (c l) (c l x)) := by
          rw [eβ l _ hx, AuxNs3443.complexDef_488, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [aux_sym_341, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have aux_sym_1492 : ∀ l, K.ι (aux_sym_2679 l (b u)) = aux_decl_588 G (c l) (aux_sym_341 V (χ l)) (fun f => M fun z => β l z (f z)) (aux_sym_341 V (χ l)) (K.ι u) := fun l => by
    have : (fun z => aux_sym_341 V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (aux_sym_341 V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [aux_sym_341, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold aux_decl_588
    rw [this]
  have e : ∀ l, K.d (b (aux_sym_2679 l u) - aux_sym_2679 l (b u)) = (aux_sym_5185 l + aux_sym_8729 l - aux_sym_5471 l) u := fun l => K.inj (by
    rw [aux_eq_lem_2387 H K (aux_sym_10448 l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, aux_sym_1323, aux_sym_1492, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, aux_sym_7858, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [aux_sym_5952 e0, aux_sym_5952 e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (aux_sym_1186 l) (n1 l)) (aux_sym_6544 l)) u

end aux_sym_7646.aux_sym_8701
