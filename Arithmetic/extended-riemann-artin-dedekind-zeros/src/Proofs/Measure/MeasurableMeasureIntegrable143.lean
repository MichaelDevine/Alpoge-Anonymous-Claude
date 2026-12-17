module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasurableMeasureIntegrableEq35

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.MeasurableMeasureNs58

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def auxDef_1910 (a : aux_decl_584 r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem aux_lem_14989 (hW : aux_sym_9833.auxDef_5356) {J : Type} [Fintype J] (a : J → aux_decl_584 r)
    (ha : ∀ j, auxDef_3059 n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p ∧ ∃ lam : ℝ≥0, AuxNs149 p (aux_sym_9676 (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (a j i) (∑ k, aux_sym_10075 (auxDef_1910 (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have h_step_15851 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by rw [h_step_15851]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose aux_sym_4879 h_step_22959 using hb
  set B : ℝ≥0 := ∑ q, aux_sym_4879 q with h_step_18648
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (h_step_22959 (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with h_step_22446
  have hε0 : 0 < ε0 := by positivity
  set h_step_49238 : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with h_step_37743
  have aux_sym_3785 : 0 < h_step_49238 := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with h_step_41166
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_step_49238
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ aux_decl_165 p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [h_step_15851] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / h_step_49238, fun μ hμ => ?_⟩
      rw [h_step_15851] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_step_49238| ≤ B / h_step_49238
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_step_49238 :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) aux_sym_3785.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ aux_sym_3785.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨h_step_55939, _, V, h_step_6005, h_step_9243, hVU, hfl⟩ := measurable_i_union_eq_lem h_step_11012 g hgm hgb
  choose aux_sym_8275 hzf using hfl
  set h_step_35845 : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card h_step_55939 + 1)) with h_step_18725
  have hε2 : 0 < h_step_35845 := by positivity
  have h_step_3844 : ∀ σ, V σ ⊆ aux_decl_165 p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal h_step_35845 := by
    intro σ
    refine (h_step_6005 σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((h_step_3844 σ).trans h_step_15851.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc h_step_43112 using hK
  have h_step_13652 : Pairwise (Function.onFun Disjoint K) := fun σ τ aux_sym_8036 => (h_step_9243 aux_sym_8036).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, h_step_51250, h_step_2235⟩ := subset_of_compact_lem K hKc h_step_13652
  let ι := {σ : h_step_55939 // (K σ).Nonempty}
  let h_step_32945 : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ aux_decl_165 p ∩ Set.Ioo (h * (aux_sym_8275 none k.1 - 1)) (h * (aux_sym_8275 none k.1 + 2))
  have h_step_43743 : ∀ (σ : h_step_55939) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * aux_sym_8275 none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (aux_sym_8275 none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((h_step_51250 σ).2 hμ), h_step_3844 σ hV⟩, by nlinarith, by nlinarith⟩
  have h_step_32660 : ∀ k, h_step_32945 k ∈ U k := fun k => h_step_43743 k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => h_step_15851 ▸ hμ.1.2
  have aux_sym_6465 : Pairwise (Function.onFun Disjoint U) := by
    intro k l aux_sym_8910
    have : k.1 ≠ l.1 := fun e => aux_sym_8910 (Subtype.ext e)
    exact (h_step_2235 this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have h_step_30259 : ∀ j i m k, auxDef_1910 (a j) (h_step_32945 k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < h_step_32945 k := (hUI k (h_step_32660 k)).1
    have h_step_48525 : (1 : ℝ≥0) ≤ (h_step_32945 k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le h_step_48525).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, h_step_32945, fun k => ?_, aux_sym_6465, fun k => ?_, h_step_32660, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((h_step_51250 k.1).1.inter (by rw [h_step_15851]; exact isOpen_Ioo)).inter isOpen_Ioo
    have h_step_16124 : U k ⊆ aux_decl_165 p := fun μ hμ => hμ.1.2
    exact ⟨hUo, h_step_16124, (p : ℝ).toNNReal,
      ⟨of_measurable_lem_2 hUo.measurableSet h_step_16124, aux_sym_2097 (hUI k), aux_lt_lem_1350 hUo ⟨h_step_32945 k, h_step_32660 k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (aux_sym_8275 none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (aux_sym_8275 none k.1 - 1)) 1 := le_max_right _ _
      have aux_sym_3668 : h * (aux_sym_8275 none k.1 - 1) ≤ max (h * (aux_sym_8275 none k.1 - 1)) 1 := le_max_left _ _
      have aux_sym_1236 := mul_le_mul_of_nonneg_left hm1 hδ.le
      have h_step_55639 := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, aux_sym_10075 (auxDef_1910 (a j) (h_step_32945 k)) (U k) i) m μ =
        ∑ k, auxDef_1910 (a j) (h_step_32945 k) i m * aux_sym_9676 (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, aux_sym_10075, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := aux_decl_165 p \ ⋃ σ, K σ
    have h_step_24546 : MeasurableSet Z := h_step_11012.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := aux_lem_19624 (p := p)
    have h_step_43784 : (measureEnnrealDef p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have h_step_48129 : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h_step_48129
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc measureEnnrealDef p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := measure_le_of_measurable_lem Z h_step_24546
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : h_step_55939, ENNReal.ofReal h_step_35845 := Finset.sum_le_sum fun σ _ => (h_step_43112 σ).le
        _ = ENNReal.ofReal (Fintype.card h_step_55939 * h_step_35845) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card h_step_55939 : ℝ) + 1) * h_step_35845 = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [h_step_18725]; field_simp
          nlinarith

    have h_step_12338 : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a j i m)) (aux_sym_9833.aux_sym_23 p ((∑ k, aux_sym_10075 (auxDef_1910 (a j) (h_step_32945 k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have aux_sym_2202 : ∀ μ, ((aux_sym_9833.aux_sym_23 p (a j i m) μ : ℝ) - aux_sym_9833.aux_sym_23 p ((∑ k, aux_sym_10075 (auxDef_1910 (a j) (h_step_32945 k)) (U k) i) m) μ) ^ 2
          ≤ (p * h_step_49238) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases h_step_41930 : μ ∈ aux_decl_165 p
        swap
        · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem h_step_41930, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * h_step_49238)]
        simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem h_step_41930]
        rw [hG]
        have hμ1 : 1 < μ := (h_step_15851 ▸ h_step_41930).1
        have hμp : μ < p := (h_step_15851 ▸ h_step_41930).2
        by_cases h_step_37855 : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := h_step_37855
          have aux_sym_5944 : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem aux_sym_5944, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [sum_eq_of_nnreal_lem_4 aux_sym_6465 _ (h_step_43743 σ μ hσ : μ ∈ U k)]
          have h_step_49709 : h_step_32945 k ∈ K σ := k.2.some_mem
          have aux_sym_6640 : 1 < h_step_32945 k := (hUI k (h_step_32660 k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (h_step_32945 k) (hKV σ h_step_49709)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / h_step_49238 - (a j i m (h_step_32945 k) : ℝ) / (h_step_32945 k) / h_step_49238| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos aux_sym_3785, div_lt_one aux_sym_3785] at hlt
          have hc : ((auxDef_1910 (a j) (h_step_32945 k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k * μ := by
            simp only [auxDef_1910, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ h_step_32945 k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k * μ| ≤ p * h_step_49238 := by
            have : (a j i m μ : ℝ) - (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (h_step_32945 k) : ℝ) / h_step_32945 k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * h_step_49238) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have aux_sym_5944 : μ ∈ Z := ⟨h_step_41930, fun hu => h_step_37855 (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem aux_sym_5944, Pi.one_apply, mul_one]
          have h_step_51441 : (∑ k, auxDef_1910 (a j) (h_step_32945 k) i m * aux_sym_9676 (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [sum_eq_of_nnreal_lem_4 aux_sym_6465 _ hk]
              exact mul_le_mul' (h_step_30259 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [sum_eq_zero_of_nnreal_lem _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have h_step_44704 : ((∑ k, auxDef_1910 (a j) (h_step_32945 k) i m * aux_sym_9676 (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 h_step_51441
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have h_step_41509 := NNReal.coe_nonneg (∑ k, auxDef_1910 (a j) (h_step_32945 k) i m * aux_sym_9676 (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have h_step_37854 := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, auxDef_1910 (a j) (h_step_32945 k) i m * aux_sym_9676 (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * h_step_49238)]
      have h_step_40943 : h_step_49238 ≤ 1 / p := min_le_left _ _
      have h_step_5966 : h_step_49238 ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * h_step_49238 ≤ 1 := by
        calc (p : ℝ) * h_step_49238 ≤ p * (1 / p) := mul_le_mul_of_nonneg_left h_step_40943 hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * h_step_49238 ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * h_step_49238 ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left h_step_5966 hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * h_step_49238 := by positivity
      have hL := aux_le_lem_561 (p := p)
      have h_step_14704 : 0 ≤ (measureEnnrealDef p).real Set.univ := measureReal_nonneg
      have h_step_1054 : 0 ≤ (measureEnnrealDef p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (measureEnnrealDef p) :=
        ((integrable_const (1 : ℝ)).indicator h_step_24546).const_mul _
      have hint : Integrable (fun μ => (p * h_step_49238) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (measureEnnrealDef p) :=
        (integrable_const _).add hi1
      unfold aux_decl_804
      calc _ ≤ ∫ μ, ((p * h_step_49238) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂measureEnnrealDef p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall aux_sym_2202)
        _ = (p * h_step_49238) ^ 2 * (measureEnnrealDef p).real Set.univ + C ^ 2 * (measureEnnrealDef p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one h_step_24546, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * h_step_49238) ^ 2 * (measureEnnrealDef p).real Set.univ ≤ (p * h_step_49238) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 h_step_14704]
            have s2 : (p * h_step_49238) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have aux_sym_7098 : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (measureEnnrealDef p).real Z ≤ (C ^ 2 + 1) * (measureEnnrealDef p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left h_step_43784 (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have aux_sym_7098 : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, aux_sym_9833.Cone.aux_sym_6029 p n (a j i) (∑ k, aux_sym_10075 (auxDef_1910 (a j) (h_step_32945 k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [aux_sym_9833.Cone.aux_sym_6029]
          exact Finset.sum_le_sum fun m hm => h_step_12338 i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [h_step_22446]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem aux_lem_20156 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (μ : ℝ) : nnrealDef_51 n (auxDef_1910 a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [auxDef_1910, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end aux_sym_10207.AuxNs829
