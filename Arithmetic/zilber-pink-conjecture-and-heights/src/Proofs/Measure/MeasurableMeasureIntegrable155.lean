module
public import Proofs.ZMod.ZmodPrimeNnrealLe10
import Proofs.Measure.MeasureIntegralPrimeEqZero4
import Proofs.Measure.MeasurableMeasureIntegral111

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
open aux_sym_1256 AuxStruct177

def aux_decl_165 (p : ℕ) : Set ℝ := Set.Ioo 1 p
def aux_sym_8188 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := aux_sym_5666 p γ ∧ ∀ μ ∉ aux_decl_165 p, γ μ = 0
def aux_sym_9676 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def nnrealIndicatorDef_3 (p : ℕ) : ℝ → ℝ≥0 := (aux_decl_165 p).indicator 1
def integralPrimeNnrealDef (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p
def integralPrimeNnrealDef_3 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂measureEnnrealDef p
def aux_decl_804 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂measureEnnrealDef p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem aux_sym_8188.aux_sym_256 : aux_sym_8188 p 0 := ⟨AuxNs4970.aux_lem_25878, fun _ _ => rfl⟩
theorem aux_sym_8188.add (h : aux_sym_8188 p γ) (h' : aux_sym_8188 p γ') : aux_sym_8188 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem aux_sym_8188.smul (h : aux_sym_8188 p γ) (c : ℝ≥0) : aux_sym_8188 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem aux_sym_8188.aux_sym_60 (h : aux_sym_8188 p γ) (h' : Measurable γ') : aux_sym_8188 p (γ - γ') :=
  ⟨h.1.aux_sym_60 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem aux_sym_8188.aux_sym_39 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, aux_sym_8188 p (f i)) :
    aux_sym_8188 p (∑ i ∈ s, f i) :=
  ⟨AuxNs4970.sum_mem_of_nnreal_finset_lem_2 fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem indicator_of_measurable_lem_2 (h : aux_sym_5666 p γ) (hU : MeasurableSet U) (hU' : U ⊆ aux_decl_165 p) :
    aux_sym_8188 p (U.indicator γ) :=
  ⟨h.aux_decl_155 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem aux_lem_31020 : aux_sym_8188 p (nnrealIndicatorDef_3 p) :=
  indicator_of_measurable_lem_2 (U := aux_decl_165 p) AuxNs4970.aux_lem_24873 measurableSet_Ioo le_rfl
theorem aux_lem_17675 (h : aux_sym_3054 η l ⊆ aux_decl_165 p) : aux_sym_8188 p (aux_sym_6937 η l) :=
  indicator_of_measurable_lem_2 (U := aux_sym_3054 η l) AuxNs4970.aux_lem_24873 measurableSet_Ioo h
theorem of_measurable_lem_2 (hU : MeasurableSet U) (h : U ⊆ aux_decl_165 p) : aux_sym_8188 p (aux_sym_9676 U) := indicator_of_measurable_lem_2 aux_sym_5666.aux_decl_6 hU h
theorem aux_eq_lem_16321 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') :
    aux_decl_804 p γ γ' = integralPrimeNnrealDef p γ γ + integralPrimeNnrealDef p γ' γ' - 2 * integralPrimeNnrealDef p γ γ' :=
  aux_sym_5666.integral_lem_12 AuxStruct177.aux_eq_zero_lem_885 h h'
theorem eq_of_nnreal_lem_165 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) :
    integralPrimeNnrealDef p δ (γ + γ') = integralPrimeNnrealDef p δ γ + integralPrimeNnrealDef p δ γ' := by
  simp only [integralPrimeNnrealDef, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable_lem AuxStruct177.aux_eq_zero_lem_885)
    (by simpa using (hδ.mul h').integrable_lem AuxStruct177.aux_eq_zero_lem_885)
omit [Fact p.Prime] in
private theorem integrable_lem_69 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (measureEnnrealDef p) :=
  ((h.aux_lem_341 AuxStruct177.aux_eq_zero_lem_885).sub (h'.aux_lem_341 AuxStruct177.aux_eq_zero_lem_885)).integrable_sq
private theorem le_of_nnreal_lem_117 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) :
    aux_decl_804 p γ γ' ≤ 2 * aux_decl_804 p γ δ + 2 * aux_decl_804 p δ γ' := by
  have aux_sym_7635 := (integrable_lem_69 h hδ).const_mul 2
  have aux_sym_4725 := (integrable_lem_69 hδ h').const_mul 2
  rw [aux_decl_804, aux_decl_804, aux_decl_804, ← integral_const_mul, ← integral_const_mul, ← integral_add aux_sym_7635 aux_sym_4725]
  refine integral_mono (integrable_lem_69 h h') (aux_sym_7635.add aux_sym_4725) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem aux_eq_lem_3971 (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, aux_sym_1256.aux_sym_5591 p η l ∧ lo η l = a ∧ aux_sym_231 η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : aux_sym_231 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [aux_sym_231]; field_simp; ring
  exact ⟨_, _, aux_lem_27333 hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem continuous_nnreal_le_lem (h : aux_sym_8188 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ aux_sym_5666 p g ∧ aux_decl_804 p γ ((aux_decl_165 p).indicator g) ≤ ε := by
  have hL := h.1.aux_lem_341 AuxStruct177.aux_eq_zero_lem_885
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (measureEnnrealDef p) := by simpa using hL
  obtain ⟨f, hf, h_step_29554⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (measureEnnrealDef p) := by simpa using h_step_29554
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((aux_decl_165 p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with aux_sym_706 | aux_sym_706
      · rw [Real.coe_toNNReal _ aux_sym_706]
      · rw [Real.toNNReal_of_nonpos aux_sym_706, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem nnreal_sum_lt_lem (hp : 7 ≤ p) (h : aux_sym_8188 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, aux_sym_1256.aux_sym_5591 p (η i) (l i) ∧ aux_sym_3054 (η i) (l i) ⊆ aux_decl_165 p) ∧
      aux_decl_804 p γ (∑ i, c i • aux_sym_6937 (η i) (l i)) < ε := by
  obtain ⟨g, aux_sym_8786, hg, h_step_9361⟩ := continuous_nnreal_le_lem h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, aux_sym_446⟩ :=
    aux_lem_32137 hp isOpen_Ioo subset_rfl aux_sym_8786 hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • aux_sym_6937 η (e i) = ∑ l ∈ Λ, g (lo η l) • aux_sym_6937 η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have h_step_42591 : aux_decl_804 p ((aux_decl_165 p).indicator g) (∑ l ∈ Λ, g (lo η l) • aux_sym_6937 η l) < ε / 4 := aux_sym_446
  have hS := AuxNs4970.sum_mem_of_nnreal_finset_lem_2 fun l (_ : l ∈ Λ) => (aux_sym_9561 (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [le_of_nnreal_lem_117 (δ := (aux_decl_165 p).indicator g) h.1 hS (hg.aux_decl_155 measurableSet_Ioo)]
theorem finset_sum_lt_lem_5 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ aux_decl_165 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ AuxNs4970.AuxNs5211 p η Λ ∧ (∀ l ∈ Λ, aux_sym_3054 η l ⊆ U) ∧
      aux_decl_804 p (aux_sym_9676 U) (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) < ε :=
  aux_lem_32137 hp hU h continuous_real_toNNReal aux_sym_5666.aux_decl_6 hε
omit [Fact p.Prime] in
private theorem sum_eq_of_finset_lem_67 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ aux_sym_3054 η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * aux_sym_6937 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ aux_sym_3054 η l
  · obtain ⟨l, hl, h_step_19882⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [aux_sym_6937, Set.indicator_of_notMem fun h' =>
         e (AuxNs4970.aux_eq_lem_4621 h.aux_sym_9193 hl' hl h' h_step_19882)]]
    simp [aux_sym_6937, h_step_19882, on l hl μ h_step_19882]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [aux_sym_6937, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem i_union_eq_of_finset_lem_6 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ aux_sym_3054 η l) :
    (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.aux_decl_269]) (by linarith [hP.aux_sym_2271])
  rw [aux_sym_9676, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem aux_eq_zero_lem_1483 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) :
    aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ = 0 := by
  rw [aux_sym_9676, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrable_lem_35 (n : ℕ) :
    Integrable (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) (measureEnnrealDef p) := by
  have : (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) = (aux_sym_3054 η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  rw [this]; exact (integrable_indicator_iff (s := aux_sym_3054 η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem card_i_union_le_of_finset_lem {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) :
    integralPrimeNnrealDef p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) =
      ∑ l ∈ Λ, (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 ∧
    integralPrimeNnrealDef_3 p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) = ∑ l ∈ Λ, (aux_sym_231 η l - lo η l) ∧
    aux_decl_804 p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) ≤
      (η * lam) ^ 2 * (Λ.card * aux_sym_197 η) := by
  have hA (l : ℝ) := (aux_sym_9561 (p := p) η l).integrable_lem AuxStruct177.aux_eq_zero_lem_885
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := sum_eq_of_finset_lem_67 (F := fun _ μ => μ ^ n) h
    (f := fun μ => (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [i_union_eq_of_finset_lem_6 h hl hμ])
    (fun μ hμ => by simp [aux_eq_zero_lem_1483 hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (aux_sym_5591.integral_eq_lem_21 (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrable_lem_35 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (aux_sym_5591.integral_eq_lem_21 (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrable_lem_35 (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [aux_decl_804]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ aux_sym_3054 η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have aux_sym_6910 := hl l hl'
      simp only [lo, aux_sym_231] at h1 h2 aux_sym_6910
      have h_step_37759 := mul_pos hP.aux_sym_5940 (by linarith [hP.aux_decl_269] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.aux_sym_5940, hP.aux_decl_269]
      have := mul_le_mul_of_nonneg_left hle hP.aux_sym_5940.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [i_union_eq_of_finset_lem_6 h hl' hμ, sum_eq_of_nnreal_finset_lem_11 h.aux_sym_9193 _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.aux_decl_269]) (by linarith [hP.aux_sym_2271])).le]
      simp only [aux_sym_6937, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [aux_eq_zero_lem_1483 hμ, sum_eq_zero_of_nnreal_finset_lem_2 _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (aux_sym_5591.integral_eq_lem_21 (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
