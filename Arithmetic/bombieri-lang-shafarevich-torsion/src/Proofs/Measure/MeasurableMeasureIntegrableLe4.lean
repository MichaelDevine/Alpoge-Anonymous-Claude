module

public import Proofs.Measure.MeasureIntegrableIntegral19
public import Proofs.Measure.MeasureIntegrableIntegralLe13

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6010
universe u
open aux_sym_10020 aux_sym_6440

section One
variable {L : Type*} [aux_sym_7861 L]

theorem norm_le_lem_253 (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem aux_le_lem_2330 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_norm_lem (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (aux_decl_825 x y) :=
  ((aux_lem_11108 x y).integrable_sq.add (aux_lem_1879 x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_le_lem_253 p))

theorem integral_dist_le_of_nnreal_lem_2 (x y : aux_sym_6440 L) (A : ℝ≥0) :
    ∫ p, aux_sym_3986 A p ∂aux_decl_825 x y ≤ dist x (x.aux_decl_133 A) ^ 2 + dist y (y.aux_decl_133 A) ^ 2 := by
  have cont := continuous_lem_165 (E := ℝ) A
  have aux_sym_2670 := integrable_of_measure_norm_lem (integrable_norm_lem_3 x) A
  have h_step_46634 := integrable_of_measure_norm_lem (integrable_norm_lem_3 y) A
  rw [integral_dist_eq_of_nnreal_lem_4, integral_dist_eq_of_nnreal_lem_4]
  rw [← aux_eq_lem_11641 x y] at aux_sym_2670 ⊢
  rw [← aux_eq_lem_6242 x y] at h_step_46634 ⊢
  have h_step_5247 := aux_sym_2670.comp_measurable measurable_fst
  have h_step_21133 := h_step_46634.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_of_measure_norm_lem (integrable_norm_lem x y) A) (h_step_5247.add h_step_21133) fun p => ?_).trans_eq
    (integral_add h_step_5247 h_step_21133)
  simp only [aux_sym_3986, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  (U : aux_sym_7861.AuxNs398 𝒰 L N) {x y : ∀ i, aux_sym_6440 (L i)}

theorem AuxNs2532.integral_eventually_le_lem (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, aux_sym_3986 A p ∂aux_decl_825 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.aux_sym_352 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_dist_le_of_nnreal_lem_2 _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def auxDef_919 (x : ∀ i, aux_sym_6440 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def iInfDef_2 (x : ∀ i, aux_sym_6440 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, auxDef_919 U x b

theorem aux_lem_12692 (x : ∀ i, aux_sym_6440 (L i)) : Antitone (auxDef_919 U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem aux_lem_23361 (x : ∀ i, aux_sym_6440 (L i)) : Antitone (iInfDef_2 U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem aux_le_lem_3632 (x : ∀ i, aux_sym_6440 (L i)) {a b : ℝ} (h : b < a) : iInfDef_2 U x a ≤ auxDef_919 U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_nhds_lem_265 (x y : ∀ i, aux_sym_6440 (L i)) (a b : ℝ) :
    Tendsto (fun i => (aux_decl_825 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (auxDef_919 U x a ⊓ auxDef_919 U y b))) := by
  simp only [aux_eq_lem_1601, auxDef_919, ← map_inf U.cls]
  exact U.tendsto_nhds_lem_153 _

theorem eq_of_measure_lem_15 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : AuxNs5105 (fun i => aux_decl_825 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (iInfDef_2 U x a ⊓ iInfDef_2 U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have h_step_29159 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (auxDef_919 U x a ⊓ auxDef_919 U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (auxDef_919 U x a' ⊓ auxDef_919 U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.tendsto_nhds_le_lem_8 (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_nhds_lem_265 U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_nhds_lem_265 U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := aux_sym_7861.tendsto_nhds_lem_204 (a := fun n : ℕ => auxDef_919 U x (a - 1 / (n + 1)) ⊓ auxDef_919 U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (aux_lem_12692 U x (h_step_29159 a hmn)) (aux_lem_12692 U y (h_step_29159 b hmn))
    rw [iInf_inf_eq, ← i_inf_eq_lem_8 (aux_lem_12692 U x), ← i_inf_eq_lem_8 (aux_lem_12692 U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (h_step_29159 a hmn)) (Ici_subset_Ici.2 (h_step_29159 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (i_inf_eq_lem_8 (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (AuxStruct315.aux_sym_5520 (inf_le_inf (aux_le_lem_3632 U x h₂) (aux_le_lem_3632 U y h₄))).trans (step h₁ h₃).1

include U in
theorem measure_integrable_exists_lem (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    AuxNs5105 (fun i => aux_decl_825 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.integral_eventually_le_lem hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂aux_decl_825 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := integral_norm_le_of_measure_lem (integrable_norm_lem (x i) (y i)) A
    rw [aux_eq_lem_11026] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := measure_exists_of_integrable_integral_lem 𝒰 (fun i => aux_decl_825 (x i) (y i)) (fun i => integrable_norm_lem _ _)
    (hC.mono fun i hi => (aux_eq_lem_11026 _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_le_lem_10 (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_norm_lem _ _) hM).1⟩

theorem aux_lem_1926 (hx : AuxNs2532 𝒰 x) : AuxNs639 (iInfDef_2 U x) := by
  obtain ⟨γ, _, hγ, int⟩ := measure_integrable_exists_lem U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine of_measure_lem_2 (aux_lem_23361 U x) (i_inf_eq_lem_18 _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iInfDef_2 U x a), ← eq_of_measure_lem_15 U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, aux_eq_lem_11026, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_nhds_lem_223
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_of_measure_continuous_lem int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (aux_le_lem_2330 p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure AuxNs2594 (x : ∀ i, aux_sym_6440 (L i)) (z : aux_sym_6440 N) : Prop where
  aux_sym_6996 : AuxNs2532 𝒰 x
  step : ∀ a, z.step a = iInfDef_2 U x a

theorem aux_exists_lem_240 (hx : AuxNs2532 𝒰 x) : ∃ z, AuxNs2594 U x z := ⟨.aux_decl_157 _ (aux_lem_1926 U hx), hx, fun _ => rfl⟩

variable {U} {z w : aux_sym_6440 N}

theorem AuxNs2594.aux_lem_392 (h : AuxNs2594 U x z) (h' : AuxNs2594 U x w) : z = w :=
  aux_sym_6440.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem AuxNs2594.integral_tendsto_of_continuous_lem (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂aux_decl_825 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂aux_decl_825 z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := measure_integrable_exists_lem U hx.aux_sym_6996 hy.aux_sym_6996
  have aux_sym_9176 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [eq_of_measure_lem_10 z w fun a b => by rw [eq_of_measure_lem_15 U hγ, hx.step, hy.step]]
  refine hγ.integral_tendsto_of_integrable_lem_2 (fun i => integrable_norm_lem _ _) int (hx.aux_sym_6996.integral_eventually_le_lem hy.aux_sym_6996) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (aux_le_lem_2330 p) aux_sym_9176]

end aux_sym_4249.AuxNs6010
