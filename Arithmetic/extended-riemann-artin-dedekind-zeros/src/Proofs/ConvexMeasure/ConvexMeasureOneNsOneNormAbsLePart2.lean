module

public import Proofs.ConvexMeasure.ConvexMeasureOneNsOneIntegrableNormIntegralPart2
public import Proofs.ConvexMeasure.ConvexMeasureOneNsIntegrableAbsLePart2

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
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem norm_le_lem_278 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrable_norm_integral_le_lem (x y : FilteredRingGrading L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (complex_analytic_eq_lem_698 x y) := by
  exact ((convex_measure_eq_lem_2558 x y).integrable_sq.add (convex_measure_eq_lem_464 x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using norm_abs_le_lem_138 p)

theorem integral_le_lem_150 (x y : FilteredRingGrading L) (A : ℝ≥0) :
    ∫ p, IsSumPrimeExistsPred2 A p ∂complex_analytic_eq_lem_698 x y ≤ dist x (x.convex_measure_le_lem_8 A) ^ 2 + dist y (y.convex_measure_le_lem_8 A) ^ 2 := by
  have key (p : ℝ × ℝ) : IsSumPrimeExistsPred2 (A : ℝ) p ≤ IsSumPrimeExistsPred2 (A : ℝ) p.1 + IsSumPrimeExistsPred2 (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [IsSumPrimeExistsPred2, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => IsSumPrimeExistsPred2 (A : ℝ) p.1) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_5260 x y).symm ▸ integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have log_sum_prod_exists_lem : Integrable (fun p : ℝ × ℝ => IsSumPrimeExistsPred2 (A : ℝ) p.2) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_2862 x y).symm ▸ integrable_prop_of_norm_lem_2 (integrable_norm_integral_eq_lem y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [integral_eq_lem_436, integral_eq_lem_436, ← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y,
    integral_map measurable_fst.aemeasurable (cont_measurable_norm_le_lem _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (cont_measurable_norm_le_lem _).aestronglyMeasurable,
    ← integral_add m1 log_sum_prod_exists_lem]
  exact integral_mono (integrable_prop_of_norm_lem_2 (integrable_norm_integral_le_lem x y) _) (m1.add log_sum_prod_exists_lem) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) {x y : ∀ i, FilteredRingGrading (L i)}

theorem TensorLiouvilleNs82.integral_eventually_lem (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, IsSumPrimeExistsPred2 A p ∂complex_analytic_eq_lem_698 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.mvpoly_poly_eq_lem_28 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (integral_le_lem_150 _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def IsConvexMeasureEqPred14 (x : ∀ i, FilteredRingGrading (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def IsConvexMeasureMemPred (x : ∀ i, FilteredRingGrading (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, IsConvexMeasureEqPred14 U x b

theorem convex_measure_eq_lem_2884 (x : ∀ i, FilteredRingGrading (L i)) : Antitone (IsConvexMeasureEqPred14 U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem convex_measure_le_lem_3064 (x : ∀ i, FilteredRingGrading (L i)) : Antitone (IsConvexMeasureMemPred U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem tendsto_le_lem_16 (x : ∀ i, FilteredRingGrading (L i)) {a b : ℝ} (h : b < a) :
    IsConvexMeasureMemPred U x a ≤ IsConvexMeasureEqPred14 U x b :=
  biInf_le _ h

theorem tendsto_eq_lem_548 (x y : ∀ i, FilteredRingGrading (L i)) (a b : ℝ) :
    Tendsto (fun i => (complex_analytic_eq_lem_698 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (IsConvexMeasureEqPred14 U x a ⊓ IsConvexMeasureEqPred14 U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = IsConvexMeasureEqPred14 U x a ⊓ IsConvexMeasureEqPred14 U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [tendsto_eq_lem_66, e] using U.tendsto_eq_lem_292 fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, CoreArithmeticExtendNs4 (L i)] in
private theorem convex_measure_eq_lem_6212 (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem convex_measure_eq_lem_7248 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : ConvexMeasureNs1630 (fun i => complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (IsConvexMeasureMemPred U x a ⊓ IsConvexMeasureMemPred U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have h_step_hyp_26754 : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (IsConvexMeasureEqPred14 U x c ⊓ IsConvexMeasureEqPred14 U y d) :=
    fun c d hc hd => (h.tendsto_le_of_closed_lem (closed a b) (h_step_hyp_26754 c d) (sub hc hd)).2 _ _
      (tendsto_eq_lem_548 U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (IsConvexMeasureMemPred U x a ⊓ IsConvexMeasureMemPred U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (convex_measure_le_lem_2072 (inf_le_inf (tendsto_le_lem_16 U x h2) (tendsto_le_lem_16 U y h4))).trans
      (((h.tendsto_le_of_closed_lem (closed _ _) (h_step_hyp_26754 c d) (sub h1 h3)).1 _
        (tendsto_eq_lem_548 U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      IsConvexMeasureEqPred14 U x (a - 1 / ((n : ℝ) + 1)) ⊓ IsConvexMeasureEqPred14 U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (convex_measure_eq_lem_2884 U x (by gcongr)) (convex_measure_eq_lem_2884 U y (by gcongr))
  have e : (⨅ n : ℕ, IsConvexMeasureEqPred14 U x (a - 1 / ((n : ℝ) + 1)) ⊓ IsConvexMeasureEqPred14 U y (b - 1 / ((n : ℝ) + 1))) =
      IsConvexMeasureMemPred U x a ⊓ IsConvexMeasureMemPred U y b := by
    simp only [IsConvexMeasureMemPred, convex_measure_prop_lem_438 (convex_measure_eq_lem_2884 U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ CoreArithmeticExtendNs4.tendsto_eq_lem_404 anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (convex_measure_eq_lem_6212 a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem integrable_norm_eq_lem_4 (hx : TensorLiouvilleNs82 𝒰 x) (hy : TensorLiouvilleNs82 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    ConvexMeasureNs1630 (fun i => complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := TensorLiouvilleNs82.integral_eventually_lem hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂complex_analytic_eq_lem_698 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i h_step_hyp_44032 h_submodule_hyp_62
    refine (norm_integral_le_of_integrable_lem_2 (integrable_norm_integral_le_lem _ _) A).trans ?_
    rw [measurable_eq_lem_174]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := convex_measure_finite_of_integrable_norm_lem 𝒰 (fun i => complex_analytic_eq_lem_698 (x i) (y i))
    (fun i => integrable_norm_integral_le_lem _ _) (hC.mono fun i h => (measurable_eq_lem_174 _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integral_le_lem_36 (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrable_norm_integral_le_lem _ _) hM).1⟩

theorem convex_measure_eq_lem_472 (hx : TensorLiouvilleNs82 𝒰 x) : ConvexMeasureRingNs (IsConvexMeasureMemPred U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := integrable_norm_eq_lem_4 U hx hx
  have h_sum_hyp_258 : γ.real univ = mass_2 N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.tendsto_eq_lem_452.congr fun _ => (measurable_eq_lem_174 _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine convex_measure_prop_of_integrable_lem_2 (μ := γ.map fun p => min p.1 p.2) (convex_measure_le_lem_3064 U x)
    (fun a => convex_measure_mem_lem_378 (IsConvexMeasureEqPred14 U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (IsConvexMeasureMemPred U x a),
      ← convex_measure_eq_lem_7248 U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, h_sum_hyp_258]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure TensorLiouvilleNs88 (x : ∀ i, FilteredRingGrading (L i)) (z : FilteredRingGrading N) : Prop where
  tensor_liouville_eq_lem_620 : TensorLiouvilleNs82 𝒰 x
  step : ∀ a, z.step a = IsConvexMeasureMemPred U x a

theorem convex_measure_exists_lem_228 (hx : TensorLiouvilleNs82 𝒰 x) : ∃ z, TensorLiouvilleNs88 U x z :=
  ⟨FilteredRingGrading.convexMeasureDef_16 (IsConvexMeasureMemPred U x) (convex_measure_eq_lem_472 U hx), hx, fun _ => rfl⟩

variable {U} {z w : FilteredRingGrading N}

theorem TensorLiouvilleNs88.convex_measure_mem_lem_14 (h : TensorLiouvilleNs88 U x z) (h' : TensorLiouvilleNs88 U x w) : z = w :=
  FilteredRingGrading.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem TensorLiouvilleNs88.tendsto_integral_eq_of_cont_abs_lem (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂complex_analytic_eq_lem_698 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂complex_analytic_eq_lem_698 z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := integrable_norm_eq_lem_4 U hx.tensor_liouville_eq_lem_620 hy.tensor_liouville_eq_lem_620
  have e : complex_analytic_eq_lem_698 z w = γ := convex_measure_eq_lem_4326 z w fun a b => by
    rw [convex_measure_eq_lem_7248 U hw, hx.step, hy.step]
  have val_fld_5594 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (norm_le_lem_278 p) val_fld_5594]
  rw [e]
  exact hw.tendsto_integral_eq_of_cont_integrable_lem_2 (fun _ => integrable_norm_integral_le_lem _ _) hint
    (fun ε hε => TensorLiouvilleNs82.integral_eventually_lem hx.tensor_liouville_eq_lem_620 hy.tensor_liouville_eq_lem_620 ε hε) hf hK

end PlacedTensorLiouville.ConvexMeasureOneNs
