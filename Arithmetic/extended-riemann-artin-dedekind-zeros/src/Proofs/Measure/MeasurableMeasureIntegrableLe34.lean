module

public import Proofs.Measure.MeasurableMeasureIntegrable94
public import Proofs.Measure.MeasureIntegrableIntegralLe59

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
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem aux_le_lem_2330 (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrable_norm_lem (x y : aux_sym_6440 L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (aux_decl_825 x y) := by
  exact ((aux_lem_11108 x y).integrable_sq.add (aux_lem_1879 x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using norm_le_lem_253 p)

theorem integral_dist_le_of_nnreal_lem_2 (x y : aux_sym_6440 L) (A : ℝ≥0) :
    ∫ p, aux_sym_3986 A p ∂aux_decl_825 x y ≤ dist x (x.aux_decl_133 A) ^ 2 + dist y (y.aux_decl_133 A) ^ 2 := by
  have key (p : ℝ × ℝ) : aux_sym_3986 (A : ℝ) p ≤ aux_sym_3986 (A : ℝ) p.1 + aux_sym_3986 (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [aux_sym_3986, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => aux_sym_3986 (A : ℝ) p.1) (aux_decl_825 x y) :=
    ((aux_eq_lem_11641 x y).symm ▸ integrable_of_measure_norm_lem (integrable_norm_lem_3 x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have aux_sym_1112 : Integrable (fun p : ℝ × ℝ => aux_sym_3986 (A : ℝ) p.2) (aux_decl_825 x y) :=
    ((aux_eq_lem_6242 x y).symm ▸ integrable_of_measure_norm_lem (integrable_norm_lem_3 y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [integral_dist_eq_of_nnreal_lem_4, integral_dist_eq_of_nnreal_lem_4, ← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y,
    integral_map measurable_fst.aemeasurable (continuous_lem_165 _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuous_lem_165 _).aestronglyMeasurable,
    ← integral_add m1 aux_sym_1112]
  exact integral_mono (integrable_of_measure_norm_lem (integrable_norm_lem x y) _) (m1.add aux_sym_1112) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  (U : aux_sym_7861.AuxNs398 𝒰 L N) {x y : ∀ i, aux_sym_6440 (L i)}

theorem AuxNs2532.integral_eventually_le_lem (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, aux_sym_3986 A p ∂aux_decl_825 (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.aux_sym_352 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (integral_dist_le_of_nnreal_lem_2 _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def auxDef_919 (x : ∀ i, aux_sym_6440 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def iInfDef_2 (x : ∀ i, aux_sym_6440 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, auxDef_919 U x b

theorem aux_lem_12692 (x : ∀ i, aux_sym_6440 (L i)) : Antitone (auxDef_919 U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem aux_lem_23361 (x : ∀ i, aux_sym_6440 (L i)) : Antitone (iInfDef_2 U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem aux_le_lem_3632 (x : ∀ i, aux_sym_6440 (L i)) {a b : ℝ} (h : b < a) :
    iInfDef_2 U x a ≤ auxDef_919 U x b :=
  biInf_le _ h

theorem tendsto_nhds_lem_265 (x y : ∀ i, aux_sym_6440 (L i)) (a b : ℝ) :
    Tendsto (fun i => (aux_decl_825 (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (auxDef_919 U x a ⊓ auxDef_919 U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = auxDef_919 U x a ⊓ auxDef_919 U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [aux_eq_lem_1601, e] using U.tendsto_nhds_lem_153 fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, aux_sym_7861 (L i)] in
private theorem i_inter_eq_lem (a b : ℝ) :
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

theorem eq_of_measure_lem_15 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : AuxNs5105 (fun i => aux_decl_825 (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (iInfDef_2 U x a ⊓ iInfDef_2 U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have h_step_23660 : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (auxDef_919 U x c ⊓ auxDef_919 U y d) :=
    fun c d hc hd => (h.tendsto_nhds_le_lem_8 (closed a b) (h_step_23660 c d) (sub hc hd)).2 _ _
      (tendsto_nhds_lem_265 U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (iInfDef_2 U x a ⊓ iInfDef_2 U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (aux_sym_5520 (inf_le_inf (aux_le_lem_3632 U x h2) (aux_le_lem_3632 U y h4))).trans
      (((h.tendsto_nhds_le_lem_8 (closed _ _) (h_step_23660 c d) (sub h1 h3)).1 _
        (tendsto_nhds_lem_265 U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      auxDef_919 U x (a - 1 / ((n : ℝ) + 1)) ⊓ auxDef_919 U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (aux_lem_12692 U x (by gcongr)) (aux_lem_12692 U y (by gcongr))
  have e : (⨅ n : ℕ, auxDef_919 U x (a - 1 / ((n : ℝ) + 1)) ⊓ auxDef_919 U y (b - 1 / ((n : ℝ) + 1))) =
      iInfDef_2 U x a ⊓ iInfDef_2 U y b := by
    simp only [iInfDef_2, i_inf_eq_lem_8 (aux_lem_12692 U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ aux_sym_7861.tendsto_nhds_lem_204 anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (i_inter_eq_lem a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem measure_integrable_exists_lem (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    AuxNs5105 (fun i => aux_decl_825 (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := AuxNs2532.integral_eventually_le_lem hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂aux_decl_825 (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i h_step_38903 h_step_51209
    refine (integral_norm_le_of_measure_lem (integrable_norm_lem _ _) A).trans ?_
    rw [aux_eq_lem_11026]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := measure_exists_of_integrable_integral_lem 𝒰 (fun i => aux_decl_825 (x i) (y i))
    (fun i => integrable_norm_lem _ _) (hC.mono fun i h => (aux_eq_lem_11026 _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integral_le_lem_10 (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrable_norm_lem _ _) hM).1⟩

theorem aux_lem_1926 (hx : AuxNs2532 𝒰 x) : AuxNs639 (iInfDef_2 U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := measure_integrable_exists_lem U hx hx
  have h_step_42243 : γ.real univ = aux_sym_127 N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.tendsto_nhds_lem_223.congr fun _ => (aux_eq_lem_11026 _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine of_measure_lem_2 (μ := γ.map fun p => min p.1 p.2) (aux_lem_23361 U x)
    (fun a => i_inf_eq_lem_18 (auxDef_919 U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iInfDef_2 U x a),
      ← eq_of_measure_lem_15 U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, h_step_42243]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure AuxNs2594 (x : ∀ i, aux_sym_6440 (L i)) (z : aux_sym_6440 N) : Prop where
  aux_sym_6996 : AuxNs2532 𝒰 x
  step : ∀ a, z.step a = iInfDef_2 U x a

theorem aux_exists_lem_240 (hx : AuxNs2532 𝒰 x) : ∃ z, AuxNs2594 U x z :=
  ⟨aux_sym_6440.aux_decl_157 (iInfDef_2 U x) (aux_lem_1926 U hx), hx, fun _ => rfl⟩

variable {U} {z w : aux_sym_6440 N}

theorem AuxNs2594.aux_lem_392 (h : AuxNs2594 U x z) (h' : AuxNs2594 U x w) : z = w :=
  aux_sym_6440.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem AuxNs2594.integral_tendsto_of_continuous_lem (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂aux_decl_825 (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂aux_decl_825 z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := measure_integrable_exists_lem U hx.aux_sym_6996 hy.aux_sym_6996
  have e : aux_decl_825 z w = γ := eq_of_measure_lem_10 z w fun a b => by
    rw [eq_of_measure_lem_15 U hw, hx.step, hy.step]
  have aux_sym_9176 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (aux_le_lem_2330 p) aux_sym_9176]
  rw [e]
  exact hw.integral_tendsto_of_integrable_lem_2 (fun _ => integrable_norm_lem _ _) hint
    (fun ε hε => AuxNs2532.integral_eventually_le_lem hx.aux_sym_6996 hy.aux_sym_6996 ε hε) hf hK

end aux_sym_4249.AuxNs6010
