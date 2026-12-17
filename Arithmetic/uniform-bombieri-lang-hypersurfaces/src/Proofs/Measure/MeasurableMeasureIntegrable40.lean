module
public import Proofs.ZMod.ZmodPrimeNnrealLe2
import Proofs.Measure.MeasureIntegralPrimeEqZero
import Proofs.Measure.MeasurableMeasureIntegralLt3

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256 AuxStruct177

def aux_decl_165 (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def aux_sym_8188 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := aux_sym_5666 p γ ∧ ∀ μ ∉ aux_decl_165 p, γ μ = 0
def aux_sym_9676 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def nnrealIndicatorDef_3 (p : ℕ) : ℝ → ℝ≥0 := (aux_decl_165 p).indicator 1
def integralPrimeNnrealDef (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂measureEnnrealDef p
def integralPrimeNnrealDef_3 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂measureEnnrealDef p
def aux_decl_804 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂measureEnnrealDef p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem aux_sym_8188.aux_sym_256 : aux_sym_8188 p 0 := ⟨AuxNs4970.aux_lem_25878, fun _ _ => rfl⟩
theorem aux_sym_8188.add (h : aux_sym_8188 p γ) (h' : aux_sym_8188 p γ') : aux_sym_8188 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem aux_sym_8188.smul (h : aux_sym_8188 p γ) (c : ℝ≥0) : aux_sym_8188 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem aux_sym_8188.aux_sym_60 (h : aux_sym_8188 p γ) (h' : Measurable γ') : aux_sym_8188 p (γ - γ') :=
  ⟨h.1.aux_sym_60 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem aux_sym_8188.aux_sym_39 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, aux_sym_8188 p (f i)) : aux_sym_8188 p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => aux_sym_8188.add) aux_sym_8188.aux_sym_256 h
private theorem indicator_of_measurable_lem_2 (h : aux_sym_5666 p γ) (hU : MeasurableSet U) (hU' : U ⊆ aux_decl_165 p) : aux_sym_8188 p (U.indicator γ) :=
  ⟨h.aux_decl_155 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem aux_lem_31020 : aux_sym_8188 p (nnrealIndicatorDef_3 p) := indicator_of_measurable_lem_2 AuxNs4970.aux_lem_24873 measurableSet_Ioo le_rfl
theorem aux_lem_17675 (h : aux_sym_3054 η l ⊆ aux_decl_165 p) : aux_sym_8188 p (aux_sym_6937 η l) := indicator_of_measurable_lem_2 AuxNs4970.aux_lem_24873 measurableSet_Ioo h
theorem of_measurable_lem_2 (hU : MeasurableSet U) (h : U ⊆ aux_decl_165 p) : aux_sym_8188 p (aux_sym_9676 U) := indicator_of_measurable_lem_2 aux_sym_5666.aux_decl_6 hU h
theorem aux_eq_lem_16321 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : aux_decl_804 p γ γ' = integralPrimeNnrealDef p γ γ + integralPrimeNnrealDef p γ' γ' - 2 * integralPrimeNnrealDef p γ γ' :=
  h.integral_lem_12 aux_eq_zero_lem_885 h'
theorem eq_of_nnreal_lem_165 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) :
    integralPrimeNnrealDef p δ (γ + γ') = integralPrimeNnrealDef p δ γ + integralPrimeNnrealDef p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable_lem aux_eq_zero_lem_885) ((hδ.mul h').integrable_lem aux_eq_zero_lem_885))
  simp only [integralPrimeNnrealDef, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_lem_69 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (measureEnnrealDef p) :=
  ((h.aux_lem_341 aux_eq_zero_lem_885).sub (h'.aux_lem_341 aux_eq_zero_lem_885)).integrable_sq
private theorem le_of_nnreal_lem_117 (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') {δ : ℝ → ℝ≥0} (hδ : aux_sym_5666 p δ) :
    aux_decl_804 p γ γ' ≤ 2 * aux_decl_804 p γ δ + 2 * aux_decl_804 p δ γ' := by
  have i₁ := (integrable_lem_69 h hδ).const_mul 2
  have i₂ := (integrable_lem_69 hδ h').const_mul 2
  rw [aux_decl_804, aux_decl_804, aux_decl_804, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_lem_69 h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem aux_eq_lem_3971 (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, aux_sym_1256.aux_sym_5591 p η l ∧ lo η l = a ∧ aux_sym_231 η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have h_step_37746 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have h_step_30203 : aux_sym_231 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [aux_sym_231]
    field_simp
    ring
  refine ⟨_, _, aux_lem_27333 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨h_step_37746.symm ▸ ha, h_step_30203.symm ▸ hb⟩, h_step_37746, h_step_30203⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem continuous_nnreal_le_lem (h : aux_sym_8188 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ aux_sym_5666 p g ∧ aux_decl_804 p γ ((aux_decl_165 p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.aux_lem_341 (aux_eq_zero_lem_885 (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have aux_sym_8338 : aux_sym_5666 p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, aux_sym_8338, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_lem_69 h.1 (aux_sym_8338.aux_decl_155 measurableSet_Ioo))
    ((h.1.aux_lem_341 aux_eq_zero_lem_885).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem nnreal_sum_lt_lem (hp : 7 ≤ p) (h : aux_sym_8188 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, aux_sym_1256.aux_sym_5591 p (η i) (l i) ∧ aux_sym_3054 (η i) (l i) ⊆ aux_decl_165 p) ∧
      aux_decl_804 p γ (∑ i, c i • aux_sym_6937 (η i) (l i)) < ε := by
  obtain ⟨g, cont, aux_sym_8338, close⟩ := continuous_nnreal_le_lem h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, aux_sym_7302, sub, close'⟩ :=
    aux_lem_32137 (U := aux_decl_165 p) hp isOpen_Ioo le_rfl cont aux_sym_8338 (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨aux_sym_7302.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • aux_sym_6937 η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • aux_sym_6937 η l]
  have := le_of_nnreal_lem_117 h.1 (AuxNs4970.sum_mem_of_nnreal_finset_lem_2 (s := Λ) fun l _ => (aux_sym_9561 η l).smul (g (lo η l)))
    (aux_sym_8338.aux_decl_155 (I := aux_decl_165 p) measurableSet_Ioo)
  change aux_decl_804 p _ _ < _ at close'
  linarith

theorem finset_sum_lt_lem_5 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ aux_decl_165 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ AuxNs4970.AuxNs5211 p η Λ ∧ (∀ l ∈ Λ, aux_sym_3054 η l ⊆ U) ∧
      aux_decl_804 p (aux_sym_9676 U) (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) < ε :=
  aux_lem_32137 hp hU h continuous_real_toNNReal aux_sym_5666.aux_decl_6 hε

omit [Fact p.Prime] in
private theorem sum_eq_of_finset_lem_67 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ aux_sym_3054 η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * aux_sym_6937 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ aux_sym_3054 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [aux_sym_6937, Set.indicator_of_notMem fun hμ' => e (AuxNs4970.aux_eq_lem_4621 h.aux_sym_9193 hl' hl hμ' hμ)]]
    simp [aux_sym_6937, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [aux_sym_6937, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem i_union_eq_of_finset_lem_6 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ aux_sym_3054 η l) :
    (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ : ℝ) = μ := by
  rw [aux_sym_9676, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).aux_subset_lem_4 hμ).1)]
private theorem aux_eq_zero_lem_1483 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) :
    aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_lem_35 (n : ℕ) : Integrable (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) (measureEnnrealDef p) := by
  have : (fun μ => μ ^ n * (aux_sym_6937 η l μ : ℝ)) = (aux_sym_3054 η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]
  rw [this, aux_sym_3054, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem card_i_union_le_of_finset_lem {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, aux_sym_231 η l ≤ lam) :
    integralPrimeNnrealDef p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) = ∑ l ∈ Λ, (aux_sym_231 η l ^ 2 - lo η l ^ 2) / 2 ∧
    integralPrimeNnrealDef_3 p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) = ∑ l ∈ Λ, (aux_sym_231 η l - lo η l) ∧
    aux_decl_804 p (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) ≤ (η * lam) ^ 2 * (Λ.card * aux_sym_197 η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := sum_eq_of_finset_lem_67 h (f := fun μ => aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ * aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [i_union_eq_of_finset_lem_6 h hl hμ, sq]) fun μ hμ => by
        simp [aux_eq_zero_lem_1483 hμ]
    rw [integralPrimeNnrealDef, funext parts, integral_finsetSum _ fun l _ => integrable_lem_35 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_eq_lem_21.2.2
  · have parts := sum_eq_of_finset_lem_67 h (f := fun μ => aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => i_union_eq_of_finset_lem_6 h hl hμ) fun μ hμ => by simp [aux_eq_zero_lem_1483 hμ]
    rw [integralPrimeNnrealDef_3, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_lem_35 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_eq_lem_21.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (aux_sym_6937 η l μ : ℝ)) (measureEnnrealDef p) := fun l _ =>
      ((aux_sym_9561 η l).integrable_lem aux_eq_zero_lem_885).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (aux_sym_6937 η l μ : ℝ) ∂measureEnnrealDef p = (η * lam) ^ 2 * (Λ.card * aux_sym_197 η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).integral_eq_lem_21.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := sum_eq_of_finset_lem_67 h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (aux_sym_9676 (⋃ l ∈ Λ, aux_sym_3054 η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • aux_sym_6937 η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [i_union_eq_of_finset_lem_6 h hl hμ, sum_eq_of_nnreal_finset_lem_11 h.aux_sym_9193 (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [aux_eq_zero_lem_1483 hμ, sum_eq_zero_of_nnreal_finset_lem_2 (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ aux_sym_3054 η l
    · obtain ⟨-, aux_sym_5940, aux_sym_2271, aux_sym_1247, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [aux_sym_231] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_5940.le
        nlinarith
    · simp [aux_sym_6937, hμ]

end aux_sym_4249.AuxNs4096
