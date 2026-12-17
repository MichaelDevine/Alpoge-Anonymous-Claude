module
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Polynomial.PolyZmodPrimeLe4
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurableMeasureIntegralLt5
public import Proofs.Measure.MeasureIntegralPrimeEqZero3
public import Proofs.Measure.MeasurableMeasureIntegralEq46

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4908

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem aux_injective_lem_32 : Function.Injective fun v : Fin 3 => AuxNs269.aux_sym_205 p (aux_sym_115 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [AuxNs269.aux_sym_205, aux_sym_115] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem aux_eq_lem_1997 (v : Fin 3) : zmodDef_246 p (AuxNs269.aux_sym_205 p (aux_sym_115 v)) = v := by
  have hinj := aux_injective_lem_32 (p := p)
  unfold zmodDef_246
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_eq_lem_872 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ zmodFinsetDef_21 p, f (zmodDef_246 p x) = ∑ v, f v := by
  classical
  unfold zmodFinsetDef_21
  rw [Finset.sum_image (fun a _ b _ h => aux_injective_lem_32 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [aux_eq_lem_1997]

theorem card_eq_lem_147 : (zmodFinsetDef_21 p).card = 3 := by
  classical
  unfold zmodFinsetDef_21
  rw [Finset.card_image_of_injective _ aux_injective_lem_32]
  simp

theorem eq_of_zmod_lem_4 {x : OnePoint (ZMod p)} (hx : x ∈ zmodFinsetDef_21 p) : AuxNs269.aux_sym_205 p (aux_sym_115 (zmodDef_246 p x)) = x := by
  classical
  unfold zmodFinsetDef_21 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [aux_eq_lem_1997]

def auxDef_10989 (p : ℕ) (x : OnePoint (ZMod p)) : AuxNs269 :=
  open Classical in
  if x ∈ zmodFinsetDef_21 p then aux_sym_115 (zmodDef_246 p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem eq_of_zmod_lem_61 (x : OnePoint (ZMod p)) : AuxNs269.aux_sym_205 p (auxDef_10989 p x) = x := by
  classical
  unfold auxDef_10989
  split_ifs with hx
  · exact eq_of_zmod_lem_4 hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem of_measurable_nnreal_lem_28 {J : Set ℝ} (aux_sym_5952 : MeasurableSet J) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [aux_sym_9833.Cone.auxDef_5939, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator aux_sym_5952).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [aux_sym_9833.Cone.auxDef_5939, show ¬ m < n by omega]

theorem nnreal_lem : aux_sym_9833.AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem of_nnreal_lem_468 (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    aux_sym_9833.Cone.aux_decl_156 p n (s • aux_sym_9833.Cone.auxDef_5939 n γ) (t • aux_sym_9833.Cone.auxDef_5939 n γ) =
      n * ((s : ℝ) * t * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p γ) (aux_sym_9833.aux_sym_23 p γ)) := by
  unfold aux_sym_9833.Cone.aux_decl_156
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p γ) (aux_sym_9833.aux_sym_23 p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, if_pos hi', integralPrimeNnrealDef, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, h] <;> ring

theorem sum_eq_lem_278 (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem sum_lem_208 (r : ℕ) : ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i = 0 := by
  unfold AuxNs829.aux_sym_7793
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem aux_le_lem_820 (r : ℕ) (i : Fin (r + 1)) : AuxNs829.aux_sym_7793 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold AuxNs829.aux_sym_7793
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have aux_sym_8999 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem sum_le_lem_387 : (∀ v, 0 ≤ aux_decl_274 v ∧ aux_decl_274 v ≤ 1) ∧ ∑ v, aux_decl_274 v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [aux_decl_274, A] <;> norm_num
  · simp [aux_decl_274, A, Fin.sum_univ_three]; norm_num

theorem log_eq_lem_26 : (measureEnnrealDef p).real Set.univ = Real.log p := by
  have h1 : (measureEnnrealDef p).real Set.univ = ((measureEnnrealDef p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, AuxNs6342.measure_log_eq_lem, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem integral_eq_of_nnreal_lem_4 (γ : ℝ → ℝ≥0) :
    ∫ μ in aux_decl_165 p, (γ μ : ℝ) * γ μ ∂measureEnnrealDef p = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p γ) (aux_sym_9833.aux_sym_23 p γ) := by
  unfold integralPrimeNnrealDef
  rw [← integral_indicator aux_sym_9833.Cone.measurable_lem_43]
  congr 1
  funext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, h]

theorem log_nnreal_le_of_measurable_lem (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) {aux_sym_5807 : ℝ≥0} {J : Set ℝ} (aux_sym_5952 : MeasurableSet J)
    (h_step_18954 : J ⊆ Set.Ici (2 * (aux_sym_5807 : ℝ)) ∩ aux_decl_165 p) {j : ℕ} (hj : j < n) :
    integralZmodPrimeDef_2 p r (zmodFinsetDef_21 p)
        (fun x => (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • aux_sym_9833.Cone.auxDef_5939 n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * aux_sym_5807) ^ 2 *
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) (aux_sym_9833.aux_sym_23 p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • aux_sym_9833.Cone.auxDef_5939 n γ with h_step_8456
  have := AuxStruct177.aux_lem_2555 (p := p)
  have h_step_23577 : Measurable γ := measurable_const.indicator aux_sym_5952
  have h_step_22584 : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = aux_sym_5807 * aux_decl_274 (zmodDef_246 p v) * γ μ := fun v μ => by
    simp [h_step_8456, aux_sym_9833.Cone.auxDef_5939, hj, Real.coe_toNNReal _ (sum_le_lem_387.1 _).1]
  have hS : ∀ μ, ∑ v ∈ zmodFinsetDef_21 p, (ω v j μ : ℝ) = 2 * aux_sym_5807 * γ μ := fun μ => by
    simp_rw [hω]
    rw [sum_eq_lem_872 (fun k => (aux_sym_5807 : ℝ) * aux_decl_274 k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, sum_le_lem_387.2]
    ring
  have hK : ∀ μ, ∑ v ∈ zmodFinsetDef_21 p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * aux_sym_5807 * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ aux_decl_165 p, (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (zmodFinsetDef_21 p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := aux_sym_9833.Cone.aux_lt_lem_227 hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ zmodFinsetDef_21 p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, h_step_22584]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (h_step_18954 h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have h_step_35581 : ∀ v ∈ zmodFinsetDef_21 p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ zmodFinsetDef_21 p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (sum_le_lem_387.2 ▸ sum_le_lem_387).1 (zmodDef_246 p v)
      have h_step_29846 : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have h_step_17229 : (0 : ℝ) ≤ aux_sym_5807 := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg h_step_17229 h_step_29846, h1.1, h1.2]
    have hd := le_of_zmod_nnreal_lem_31 hp card_eq_lem_147 hsum h_step_35581
    unfold aux_sym_9833.Cone.zmodNnrealFinsetDef_25
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (aux_sym_3839 (zmodFinsetDef_21 p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold integralZmodPrimeDef_2
  have h_step_12032 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (measureEnnrealDef p |>.restrict (aux_decl_165 p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp h_step_23577).mul (measurable_coe_nnreal_real.comp h_step_23577)).aestronglyMeasurable
    · rw [h_step_22584]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * aux_sym_5807) ^ 2 * ((γ μ : ℝ) * γ μ))
      (measureEnnrealDef p |>.restrict (aux_decl_165 p)) :=
    (integrable_const _).add (h_step_12032.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem aux_sym_9833.Cone.measurable_lem_43 fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (zmodFinsetDef_21 p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (zmodFinsetDef_21 p) ω j μ : ℝ)
    have aux_sym_4200 : ∀ i : Fin (r + 1), (g * AuxNs829.aux_sym_7793 r i + r * aux_sym_5807 * γ μ) ^ 2 =
        g ^ 2 * AuxNs829.aux_sym_7793 r i ^ 2 + 2 * g * (r * aux_sym_5807 * γ μ) * AuxNs829.aux_sym_7793 r i + (r * aux_sym_5807 * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => aux_sym_4200 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_lem_208, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have aux_sym_4352 : ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => aux_le_lem_820 r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have h_step_32793 : 0 ≤ ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 aux_sym_4352 h_step_32793 zero_le_one]
  · rw [integral_add (integrable_const _) (h_step_12032.const_mul _),
      integral_const, integral_const_mul, integral_eq_of_nnreal_lem_4, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (measureEnnrealDef p).real (aux_decl_165 p) ≤ Real.log p :=
      log_eq_lem_26 (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end aux_sym_10207.AuxNs4908
