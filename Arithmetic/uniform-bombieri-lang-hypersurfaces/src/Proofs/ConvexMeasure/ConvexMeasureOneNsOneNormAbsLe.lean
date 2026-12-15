module

public import Proofs.ConvexMeasure.ConvexMeasureOneNsOneIntegrableNormIntegral
public import Proofs.ConvexMeasure.ConvexMeasureOneNsIntegrableAbsLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureOneNs
universe u
open CoreArithmeticNs3666 FilteredRingGrading

section One
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem norm_abs_le_lem_138 (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem norm_le_lem_278 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_norm_integral_le_lem (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (complex_analytic_eq_lem_698 x y) :=
  ((convex_measure_eq_lem_2558 x y).integrable_sq.add (convex_measure_eq_lem_464 x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_abs_le_lem_138 p))

theorem integral_le_lem_150 (x y : FilteredRingGrading L) (A : ℝ≥0) :
    ∫ p, IsSumPrimeExistsPred2 A p ∂complex_analytic_eq_lem_698 x y ≤ dist x (x.convex_measure_le_lem_8 A) ^ 2 + dist y (y.convex_measure_le_lem_8 A) ^ 2 := by
  have cont := cont_measurable_norm_le_lem (E := ℝ) A
  have val_fld_1504 := integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem x) A
  have h_eq_hyp_8130 := integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem y) A
  rw [integral_eq_lem_436, integral_eq_lem_436]
  rw [← convex_measure_eq_lem_5260 x y] at val_fld_1504 ⊢
  rw [← convex_measure_eq_lem_2862 x y] at h_eq_hyp_8130 ⊢
  have h_eq_hyp_882 := val_fld_1504.comp_measurable measurable_fst
  have h_eq_hyp_3730 := h_eq_hyp_8130.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_prop_of_norm_lem_2 (integrable_norm_integral_le_lem x y) A) (h_eq_hyp_882.add h_eq_hyp_3730) fun p => ?_).trans_eq
    (integral_add h_eq_hyp_882 h_eq_hyp_3730)
  simp only [IsSumPrimeExistsPred2, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) {x y : ∀ i, FilteredRingGrading (L i)}

theorem TensorLiouvilleNs82.integral_eventually_lem (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, IsSumPrimeExistsPred2 A p ∂complex_analytic_eq_lem_698 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.mvpoly_poly_eq_lem_28 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (integral_le_lem_150 _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def IsConvexMeasureEqPred14 (x : ∀ i, FilteredRingGrading (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def IsConvexMeasureMemPred (x : ∀ i, FilteredRingGrading (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, IsConvexMeasureEqPred14 U x b

theorem convex_measure_eq_lem_2884 (x : ∀ i, FilteredRingGrading (L i)) : Antitone (IsConvexMeasureEqPred14 U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem convex_measure_le_lem_3064 (x : ∀ i, FilteredRingGrading (L i)) : Antitone (IsConvexMeasureMemPred U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem tendsto_le_lem_16 (x : ∀ i, FilteredRingGrading (L i)) {a b : ℝ} (h : b < a) : IsConvexMeasureMemPred U x a ≤ IsConvexMeasureEqPred14 U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_eq_lem_548 (x y : ∀ i, FilteredRingGrading (L i)) (a b : ℝ) :
    Tendsto (fun i => (complex_analytic_eq_lem_698 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (IsConvexMeasureEqPred14 U x a ⊓ IsConvexMeasureEqPred14 U y b))) := by
  simp only [tendsto_eq_lem_66, IsConvexMeasureEqPred14, ← map_inf U.cls]
  exact U.tendsto_eq_lem_292 _

theorem convex_measure_eq_lem_7248 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : ConvexMeasureNs1630 (fun i => complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (IsConvexMeasureMemPred U x a ⊓ IsConvexMeasureMemPred U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have h_eq_hyp_5032 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (IsConvexMeasureEqPred14 U x a ⊓ IsConvexMeasureEqPred14 U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (IsConvexMeasureEqPred14 U x a' ⊓ IsConvexMeasureEqPred14 U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.tendsto_le_of_closed_lem (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_eq_lem_548 U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_eq_lem_548 U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun n : ℕ => IsConvexMeasureEqPred14 U x (a - 1 / (n + 1)) ⊓ IsConvexMeasureEqPred14 U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (convex_measure_eq_lem_2884 U x (h_eq_hyp_5032 a hmn)) (convex_measure_eq_lem_2884 U y (h_eq_hyp_5032 b hmn))
    rw [iInf_inf_eq, ← convex_measure_prop_lem_438 (convex_measure_eq_lem_2884 U x), ← convex_measure_prop_lem_438 (convex_measure_eq_lem_2884 U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (h_eq_hyp_5032 a hmn)) (Ici_subset_Ici.2 (h_eq_hyp_5032 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (convex_measure_prop_lem_438 (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf (tendsto_le_lem_16 U x h₂) (tendsto_le_lem_16 U y h₄))).trans (step h₁ h₃).1

include U in
theorem integrable_norm_eq_lem_4 (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    ConvexMeasureNs1630 (fun i => complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.integral_eventually_lem hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂complex_analytic_eq_lem_698 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := norm_integral_le_of_integrable_lem_2 (integrable_norm_integral_le_lem (x i) (y i)) A
    rw [measurable_eq_lem_174] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := convex_measure_finite_of_integrable_norm_lem 𝒰 (fun i => complex_analytic_eq_lem_698 (x i) (y i)) (fun i => integrable_norm_integral_le_lem _ _)
    (hC.mono fun i hi => (measurable_eq_lem_174 _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_le_lem_36 (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_norm_integral_le_lem _ _) hM).1⟩

theorem convex_measure_eq_lem_472 (hx : TensorLiouvilleNs82 𝒰 x) : ConvexMeasureRingNs (IsConvexMeasureMemPred U x) := by
  obtain ⟨γ, _, hγ, int⟩ := integrable_norm_eq_lem_4 U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine convex_measure_prop_of_integrable_lem_2 (convex_measure_le_lem_3064 U x) (convex_measure_mem_lem_378 _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (IsConvexMeasureMemPred U x a), ← convex_measure_eq_lem_7248 U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, measurable_eq_lem_174, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_eq_lem_452
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_prop_of_cont_lem_2 int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (norm_le_lem_278 p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure TensorLiouvilleNs88 (x : ∀ i, FilteredRingGrading (L i)) (z : FilteredRingGrading N) : Prop where
  tensor_liouville_eq_lem_620 : TensorLiouvilleNs82 𝒰 x
  step : ∀ a, z.step a = IsConvexMeasureMemPred U x a

theorem convex_measure_exists_lem_228 (hx : TensorLiouvilleNs82 𝒰 x) : ∃ z, TensorLiouvilleNs88 U x z := ⟨.convexMeasureDef_16 _ (convex_measure_eq_lem_472 U hx), hx, fun _ => rfl⟩

variable {U} {z w : FilteredRingGrading N}

theorem TensorLiouvilleNs88.convex_measure_mem_lem_14 (h : TensorLiouvilleNs88 U x z) (h' : TensorLiouvilleNs88 U x w) : z = w :=
  FilteredRingGrading.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem TensorLiouvilleNs88.tendsto_integral_eq_of_cont_abs_lem (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂complex_analytic_eq_lem_698 z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := integrable_norm_eq_lem_4 U hx.tensor_liouville_eq_lem_620 hy.tensor_liouville_eq_lem_620
  have val_fld_5594 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [convex_measure_eq_lem_4326 z w fun a b => by rw [convex_measure_eq_lem_7248 U hγ, hx.step, hy.step]]
  refine hγ.tendsto_integral_eq_of_cont_integrable_lem_2 (fun i => integrable_norm_integral_le_lem _ _) int (hx.tensor_liouville_eq_lem_620.integral_eventually_lem hy.tensor_liouville_eq_lem_620) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (norm_le_lem_278 p) val_fld_5594]

end PlacedTensorLiouville.ConvexMeasureOneNs
