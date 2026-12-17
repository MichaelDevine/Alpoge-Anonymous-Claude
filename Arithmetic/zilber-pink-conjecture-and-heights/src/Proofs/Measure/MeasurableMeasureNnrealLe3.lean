module
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Measure.MeasurableLe
public import Proofs.Measure.MeasureZmodNnreal37

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

namespace AuxNs5789

theorem aux_le_lem_3262 {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ aux_sym_8356 γ om i := by
  unfold aux_sym_8356
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem aux_le_lem_6603 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : auxDef_2225 e om i ≤ auxDef_4841 γ e om i := by
  have h := aux_le_lem_3262 (γ := γ) hom i
  unfold auxDef_2225 auxDef_4841
  exact max_le_max (by linarith) le_rfl

theorem aux_le_lem_8352 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : auxDef_4841 γ e om (i + 1) ≤ auxDef_4841 γ e om i := by
  have h1 : aux_sym_8356 γ om (i + 1) = om i := by simp [aux_sym_8356]
  have h := aux_le_lem_3262 (γ := γ) hom i
  unfold auxDef_4841
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem aux_le_lem_7325 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : auxDef_2225 e om (i + 1) ≤ auxDef_2225 e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold auxDef_2225
  exact max_le_max (by linarith) le_rfl

theorem aux_eq_zero_lem_777 {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : auxDef_4841 γ e om i = 0 := by
  have h1 : aux_sym_8356 γ om i = 0 := by
    have aux_sym_8999 : i ≠ 0 := by omega
    simp only [aux_sym_8356, aux_sym_8999, ↓reduceIte]
    exact hz _ (by omega)
  unfold auxDef_4841
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem aux_eq_zero_lem_1069 {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : auxDef_2225 e om i = 0 := by
  unfold auxDef_2225
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem aux_le_lem_3768 {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (aux_sym_9176 : 0 ≤ C) (i : ℕ) :
    auxDef_4841 γ e om i ≤ C + 1 := by
  have hp : aux_sym_8356 γ om i ≤ C + 1 := by
    unfold aux_sym_8356
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold auxDef_4841
  exact max_le (by linarith) (by linarith)

theorem aux_le_lem_6790 {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (aux_sym_9176 : 0 ≤ C) (i : ℕ) :
    auxDef_2225 e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold auxDef_2225
  exact max_le (by linarith) (by linarith)

theorem aux_eq_lem_479 (γ e : ℝ) (N : ℕ) : aux_sym_338 γ e (N + 1) = aux_sym_153 γ e (aux_sym_338 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem aux_eq_zero_lem_411 {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → aux_sym_338 γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : aux_sym_338 γ e (r + 1) i = 0 := by
  rw [aux_eq_lem_479]
  unfold aux_sym_153
  rw [aux_eq_zero_lem_777 he hz hi, aux_eq_zero_lem_1069 he hz (by omega)]
  norm_num

end AuxNs5789

theorem nnreal_eq_lem_60 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((aux_sym_338 γ e N i μ : ℝ≥0) : ℝ) = AuxNs5789.aux_sym_338 (γ μ) e N i :=
  Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)

theorem nnreal_eq_lem_86 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((aux_sym_338 γ e N j μ : ℝ≥0) : ℝ)) = AuxNs5789.aux_sym_338 (γ μ) e N := by
  funext j
  exact nnreal_eq_lem_60 γ e N j μ

theorem aux_eq_lem_14410 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    auxDef_4841 γ e (aux_sym_338 γ e N) = fun i μ => (AuxNs5789.auxDef_4841 (γ μ) e (AuxNs5789.aux_sym_338 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (AuxNs5789.auxDef_4841 (γ μ) e (fun j => ((aux_sym_338 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [nnreal_eq_lem_86]

theorem aux_eq_lem_9304 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    auxDef_2225 e (aux_sym_338 γ e N) = fun i μ => (AuxNs5789.auxDef_2225 e (AuxNs5789.aux_sym_338 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (AuxNs5789.auxDef_2225 e (fun j => ((aux_sym_338 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [nnreal_eq_lem_86]

theorem nnreal_eq_lem_32 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((auxDef_4841 γ e (aux_sym_338 γ e N) i μ : ℝ≥0) : ℝ) = AuxNs5789.auxDef_4841 (γ μ) e (AuxNs5789.aux_sym_338 (γ μ) e N) i := by
  rw [aux_eq_lem_14410]
  exact Real.coe_toNNReal _ (by unfold AuxNs5789.auxDef_4841; exact le_max_right _ _)

theorem nnreal_eq_lem_57 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((auxDef_2225 e (aux_sym_338 γ e N) i μ : ℝ≥0) : ℝ) = AuxNs5789.auxDef_2225 e (AuxNs5789.aux_sym_338 (γ μ) e N) i := by
  rw [aux_eq_lem_9304]
  exact Real.coe_toNNReal _ (by unfold AuxNs5789.auxDef_2225; exact le_max_right _ _)

theorem aux_eq_lem_7961 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (auxDef_4841 γ e (aux_sym_338 γ e N) i μ + auxDef_2225 e (aux_sym_338 γ e N) i μ) / 2) = aux_sym_338 γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, nnreal_eq_lem_32, nnreal_eq_lem_57, nnreal_eq_lem_60, AuxNs5789.aux_eq_lem_479]
  simp [AuxNs5789.aux_sym_153]

theorem aux_sym_7464 (γ : ℝ → ℝ) (e : ℝ) : aux_sym_338 γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem aux_le_lem_9494 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    auxDef_2225 e (aux_sym_338 γ e N) ≤ auxDef_4841 γ e (aux_sym_338 γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, nnreal_eq_lem_32, nnreal_eq_lem_57]
  exact AuxNs5789.aux_le_lem_6603 (AuxNs5789.aux_lem_11652 he N) i

theorem of_measurable_lem_32 {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    AuxNs5949 n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurable_lem_93 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => AuxNs5789.auxDef_4841 (γ μ) e (AuxNs5789.aux_sym_338 (γ μ) e N) i := by
  have hr := fun j => AuxNs5789.measurable_lem_155 hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [AuxNs5789.auxDef_4841, AuxNs5789.aux_sym_8356, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [AuxNs5789.auxDef_4841, AuxNs5789.aux_sym_8356, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurable_lem_159 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => AuxNs5789.auxDef_2225 e (AuxNs5789.aux_sym_338 (γ μ) e N) i := by
  have hr := fun j => AuxNs5789.measurable_lem_155 hγ e N j
  simp only [AuxNs5789.auxDef_2225]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem aux_eq_zero_lem_738 {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → AuxNs5789.aux_sym_338 (γ μ) e r j = 0 := by
  intro j hj
  rw [← nnreal_eq_lem_60, hz j hj μ, NNReal.coe_zero]

theorem of_measurable_lem_45 {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0) : AuxNs5949 n (auxDef_4841 γ e (aux_sym_338 γ e r)) := by
  rw [aux_eq_lem_14410]
  exact of_measurable_lem_32 (C := r / 4 + 1) (fun i => measurable_lem_93 h_step_23577 e r i)
    (fun i μ => AuxNs5789.aux_le_lem_3768 (fun j => AuxNs5789.aux_le_lem_10187 (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => AuxNs5789.aux_le_lem_8352 (AuxNs5789.aux_lem_11652 he r) i)
    (fun μ i hi => AuxNs5789.aux_eq_zero_lem_777 he (aux_eq_zero_lem_738 hz μ) (by omega))

theorem of_measurable_lem_30 {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0) : AuxNs5949 n (auxDef_2225 e (aux_sym_338 γ e r)) := by
  rw [aux_eq_lem_9304]
  exact of_measurable_lem_32 (C := r / 4 + 1) (fun i => measurable_lem_159 h_step_23577 e r i)
    (fun i μ => AuxNs5789.aux_le_lem_6790 (fun j => AuxNs5789.aux_le_lem_10187 (hγ μ) he r j) he (by positivity) i)
    (fun μ i => AuxNs5789.aux_le_lem_7325 (AuxNs5789.aux_lem_11652 he r) i)
    (fun μ i hi => AuxNs5789.aux_eq_zero_lem_1069 he (aux_eq_zero_lem_738 hz μ) (by omega))

theorem of_measurable_lem_21 {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → AuxNs5789.aux_sym_338 (γ μ) e N j = 0) : AuxNs5949 n (aux_sym_338 γ e N) :=
  of_measurable_lem_32 (C := N / 4) (fun i => AuxNs5789.measurable_lem_155 h_step_23577 e N i)
    (fun i μ => AuxNs5789.aux_le_lem_10187 (hγ μ) he N i)
    (fun μ i => AuxNs5789.aux_lem_11652 he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem aux_eq_zero_lem_2075 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → AuxNs5789.aux_sym_338 (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact AuxNs5789.aux_eq_zero_lem_411 he (aux_eq_zero_lem_738 (hz r (by omega)) μ) hj

end aux_sym_9833
