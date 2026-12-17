import Proofs.Measure.MeasureMatrixComplex12

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
open aux_sym_5465

theorem aux_lem_27632 : AuxStruct12 → complexEventuallyFilterDef_5 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ aux_sym_5952
  have aux_sym_10448 : ∀ l, detDef_3 (c l) := fun l => ((H.D1 n Z).1 _ (hp.aux_sym_5811 l)).1
  have t1 : ∀ l, AuxNs147 (A l) (aux_sym_341 V (χ l)) := fun l => aux_lem_30729 (hp.test l)
  have aux_sym_7125 : ∀ l, AuxNs147 (A l) (aux_sym_3558 G (χ l)) := fun l => aux_lem_20772 (hp.test l)
  choose C0 p0 h0 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (aux_sym_7125 l) (t1 l)
  choose aux_sym_2246 p2 h2 using fun l => H.aux_sym_9461 n V G Z K (c l) (A l) _ _ (aux_sym_10448 l) (hp.sub l) (t1 l) (aux_sym_7125 l)
  obtain ⟨C, h5⟩ := H.aux_sym_3065.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, aux_decl_588 G (c l) (aux_sym_341 V (χ l)) id (aux_sym_341 V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, aux_decl_588 G (c l) (aux_sym_341 V (χ l)) id (aux_sym_341 V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (aux_sym_10448 l) h).1
        simp only [aux_decl_588, AuxNs3443.ext, Set.indicator_of_mem h, id, aux_sym_341, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [aux_decl_588, AuxNs3443.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (aux_sym_2246 l + C1 l)) * |C|)] with k aux_sym_3389 aux_sym_8407
  have aux_sym_5344 : complexDef_456 (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (aux_decl_401 k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (aux_decl_401 k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (aux_decl_401 k).le
  choose aux_sym_3415 n0 e0 using fun l => h0 l _ _ pos aux_sym_5344
  choose aux_sym_6754 n1 e1 using fun l => h1 l _ _ pos aux_sym_5344
  choose aux_sym_10151 aux_sym_6544 e2 using fun l => h2 l _ _ pos aux_sym_5344
  refine ⟨∑ l, aux_sym_3415 l, ∑ l, (aux_sym_10151 l - aux_sym_6754 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (aux_sym_6544 l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, aux_decl_588 G (c l) (aux_sym_341 V (χ l)) (integralNormDef_2 κ (1 / ((k : ℝ) + 1))) (aux_sym_341 V (χ l)) (K.ι u) -
        aux_decl_588 G (c l) (aux_sym_341 V (χ l)) id (aux_sym_341 V (χ l)) (K.ι u) = K.ι (K.d (aux_sym_3415 l u) + aux_sym_3415 l (K.d u) + (aux_sym_10151 l - aux_sym_6754 l) u) := fun l => by
      have q := (h5 _ (aux_decl_401 k) _ _ (aux_lem_16171 H K (aux_sym_10448 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        aux_eq_lem_2387 H K (aux_sym_10448 l) (hp.sub l) (hp.test l) (t1 l) (aux_lem_3363 aux_sym_5344) (e0 l u), e0, e1, e2,
        aux_eq_lem_15189 (F := integralNormDef_2 κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.aux_sym_6275 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.aux_sym_6275 f))
          (F₂ := id) (eq_add_of_sub_eq q),
        aux_eq_lem_15189 (F := fun f => G.aux_sym_6275 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.aux_sym_6275 f))
          (F₁ := fun f => G.aux_sym_6275 (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.aux_sym_6275 f)) rfl,
        aux_eq_lem_15145 H K (aux_sym_10448 l) (hp.sub l) (hp.test l) (aux_lem_3363 aux_sym_5344)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, aux_sym_3415 l) u) + (∑ l, aux_sym_3415 l) (K.d u) + (∑ l, (aux_sym_10151 l - aux_sym_6754 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, aux_sym_5952]

end aux_sym_7646.aux_sym_8701
