module
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasureZmodPrime179

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

def AuxNs5741 (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ aux_decl_165 p, γ μ = 0

theorem AuxNs5741.add {γ γ' : ℝ → ℝ≥0} (h : AuxNs5741 p γ) (h' : AuxNs5741 p γ') : AuxNs5741 p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, aux_sym_6589⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [aux_sym_6589 μ hμ, hv' μ hμ]

theorem AuxNs5741.aux_sym_39 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, AuxNs5741 p (γ i)) :
    AuxNs5741 p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact AuxNs5741.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem AuxNs5741.aux_sym_60 {γ γ' : ℝ → ℝ≥0} (h : AuxNs5741 p γ) (h' : Measurable γ') : AuxNs5741 p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, aux_sym_6589⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [aux_sym_6589 μ hμ]

theorem of_measurable_lem_50 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) :
    AuxNs5741 p (aux_sym_9676 U) := by
  exact ⟨measurable_lem_170 hU, ⟨p, aux_le_lem_8580 hW hUI⟩, fun μ hμ => aux_eq_zero_lem_1483 fun h => hμ (hUI h)⟩

theorem aux_lem_1550 {η l : ℝ} (h_step_3053 : aux_sym_3054 η l ⊆ aux_decl_165 p) : AuxNs5741 p ((lo η l).toNNReal • aux_sym_6937 η l) := by
  have hA := aux_lem_17675 h_step_3053
  have h1 : ∀ μ, aux_sym_6937 η l μ ≤ 1 := fun μ => by
    unfold aux_sym_6937
    by_cases hμ : μ ∈ aux_sym_3054 η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {m : ℕ}

private def aux_decl_945 (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem of_nnreal_lem_416 {γ : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    AuxNs5949 n (aux_decl_945 m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold aux_decl_945; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold aux_decl_945; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold aux_decl_945; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold aux_decl_945; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem eq_of_nnreal_lem_515 (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    aux_decl_945 m d (γ + γ') = aux_decl_945 m d γ + aux_decl_945 m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold aux_decl_945
  split_ifs <;> simp [smul_add]

private theorem eq_zero_of_nnreal_lem_5 (m : ℕ) (d : ℝ≥0) : aux_decl_945 m d 0 = 0 := by
  funext i
  unfold aux_decl_945
  split_ifs <;> simp

private theorem le_of_nnreal_lem_160 {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    aux_decl_945 m d γ i μ ≤ aux_decl_945 m d' γ i μ := by
  unfold aux_decl_945
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem eq_of_nnreal_lem_317 {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • auxDef_5939 m γ + d • auxDef_5939 (m + 1) γ = aux_decl_945 m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold auxDef_5939 aux_decl_945
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem eq_of_nnreal_lem_232 (m : ℕ) (γ : ℝ → ℝ≥0) : auxDef_5939 (m + 1) γ = aux_decl_945 m 1 γ := by
  funext i
  unfold auxDef_5939 aux_decl_945
  split_ifs <;> first | omega | simp

private theorem eq_of_nnreal_lem_9 (m : ℕ) (γ : ℝ → ℝ≥0) : auxDef_5939 m γ = aux_decl_945 m 0 γ := by
  funext i
  unfold auxDef_5939 aux_decl_945
  split_ifs <;> first | omega | simp

private theorem eq_of_nnreal_lem_284 (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    integralPrimeNnrealDef p (c • γ) (d • γ') = (c : ℝ) * d * integralPrimeNnrealDef p γ γ' := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem eq_of_nnreal_lem_447 (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    aux_decl_804 p (c • γ) (c • γ') = (c : ℝ) ^ 2 * aux_decl_804 p γ γ' := by
  unfold aux_decl_804
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem aux_eq_zero_lem_197 : aux_decl_804 p 0 0 = 0 := by
  unfold aux_decl_804
  simp

private theorem le_of_nnreal_lem_163 (γ γ' : ℝ → ℝ≥0) : 0 ≤ integralPrimeNnrealDef p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem eq_zero_of_nnreal_lem_23 {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ aux_decl_165 p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ aux_decl_165 p, aux_decl_945 m d γ i μ = 0 := fun μ hμ => by
  unfold aux_decl_945
  split_ifs <;> simp [h μ hμ]

private theorem eq_of_nnreal_lem_468 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n)
    (d d' : ℝ≥0) : aux_decl_156 p n (aux_decl_945 m d γ) (aux_decl_945 m d' γ') = ((m : ℝ) + (d : ℝ) * d') * integralPrimeNnrealDef p γ γ' := by
  unfold aux_decl_156
  have hi : ∀ i, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_decl_945 m d γ i)) (aux_sym_9833.aux_sym_23 p (aux_decl_945 m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * integralPrimeNnrealDef p γ γ' := fun i => by
    rw [eq_of_nnreal_lem_292 (eq_zero_of_nnreal_lem_23 hγ.2.2 i), eq_of_nnreal_lem_292 (eq_zero_of_nnreal_lem_23 hγ'.2.2 i)]
    unfold aux_decl_945
    split_ifs
    · ring
    · rw [eq_of_nnreal_lem_284]
    · rw [aux_eq_zero_lem_2140]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, finset_sum_lem_17 hm]
  ring

private theorem eq_of_nnreal_lem_494 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n)
    (d : ℝ≥0) : aux_sym_6029 p n (aux_decl_945 m d γ) (aux_decl_945 m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * aux_decl_804 p γ γ' := by
  unfold aux_sym_6029
  have hi : ∀ i, aux_decl_804 p (aux_sym_9833.aux_sym_23 p (aux_decl_945 m d γ i)) (aux_sym_9833.aux_sym_23 p (aux_decl_945 m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * aux_decl_804 p γ γ' := fun i => by
    rw [eq_of_nnreal_lem_292 (eq_zero_of_nnreal_lem_23 hγ.2.2 i), eq_of_nnreal_lem_292 (eq_zero_of_nnreal_lem_23 hγ'.2.2 i)]
    unfold aux_decl_945
    split_ifs
    · ring
    · rw [eq_of_nnreal_lem_447]
    · rw [aux_eq_zero_lem_197]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, finset_sum_lem_17 hm]
  ring

def zmodNnrealDef_5 (S : aux_sym_10109 D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  zmodNnrealDef_14 S n (auxDef_5939 (m + 1) γ) (auxDef_5939 m γ) E₁ E₂ v

def zmodNnrealDef_23 (S : aux_sym_10109 D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  zmodNnrealDef_14 S n (ε • auxDef_5939 m γ + (1 - ε) • auxDef_5939 (m + 1) γ) ((1 - ε) • auxDef_5939 m γ + ε • auxDef_5939 (m + 1) γ) E₁ E₂ v

private theorem eq_of_zmod_nnreal_lem_19 (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_5 S n m γ E₁ E₂ v = zmodNnrealDef_14 S n (aux_decl_945 m 1 γ) (aux_decl_945 m 0 γ) E₁ E₂ v := by
  unfold zmodNnrealDef_5
  rw [eq_of_nnreal_lem_232, eq_of_nnreal_lem_9]

private theorem eq_of_zmod_nnreal_lem_28 {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_23 S n m ε γ E₁ E₂ v = zmodNnrealDef_14 S n (aux_decl_945 m (1 - ε) γ) (aux_decl_945 m ε γ) E₁ E₂ v := by
  unfold zmodNnrealDef_23
  rw [eq_of_nnreal_lem_317 (add_tsub_cancel_of_le hε), eq_of_nnreal_lem_317 (tsub_add_cancel_of_le hε)]

private theorem eq_zero_of_zmod_lem_4 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) : zmodNnrealDef_14 S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := aux_lem_14401 (p := p) hE v
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [aux_eq_zero_lem_1251 S hL.aux_decl_90, aux_eq_zero_lem_1251 S hL.snd, aux_sym_4274]

theorem eq_of_zmod_nnreal_lem_4 (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n (nnrealDef_63 U m ε) (nnrealDef_76 U m ε) E₁ E₂ v = zmodNnrealDef_23 S n m ε (aux_sym_9676 U) E₁ E₂ v := by
  rw [eq_of_zmod_nnreal_lem_28 S hε]
  rfl

theorem eq_of_zmod_nnreal_lem_89 {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_5 S n m (γ + γ') E₁ E₂ v = zmodNnrealDef_5 S n m γ E₁ E₂ v ⊞₂ zmodNnrealDef_5 S n m γ' E₁ E₂ v := by
  rw [eq_of_zmod_nnreal_lem_19, eq_of_zmod_nnreal_lem_19, eq_of_zmod_nnreal_lem_19, eq_of_nnreal_lem_515, eq_of_nnreal_lem_515]
  exact eq_of_zmod_lem_200 S (of_nnreal_lem_416 hγ hm le_rfl) (of_nnreal_lem_416 hγ' hm le_rfl) (of_nnreal_lem_416 hγ hm zero_le)
    (of_nnreal_lem_416 hγ' hm zero_le) hE v

theorem eq_of_zmod_nnreal_lem_45 {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_23 S n m ε (γ + γ') E₁ E₂ v = zmodNnrealDef_23 S n m ε γ E₁ E₂ v ⊞₂ zmodNnrealDef_23 S n m ε γ' E₁ E₂ v := by
  rw [eq_of_zmod_nnreal_lem_28 S hε, eq_of_zmod_nnreal_lem_28 S hε, eq_of_zmod_nnreal_lem_28 S hε, eq_of_nnreal_lem_515, eq_of_nnreal_lem_515]
  exact eq_of_zmod_lem_200 S (of_nnreal_lem_416 hγ hm tsub_le_self) (of_nnreal_lem_416 hγ' hm tsub_le_self) (of_nnreal_lem_416 hγ hm hε)
    (of_nnreal_lem_416 hγ' hm hε) hE v

theorem nnreal_of_zmod_lem_3 {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_23 S n m ε γ E₁ E₂ v) (zmodNnrealDef_23 S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * integralPrimeNnrealDef p γ γ' := by
  have aux_sym_3785 : ε ≤ 1 := hε.trans tsub_le_self
  rw [eq_of_zmod_nnreal_lem_28 S aux_sym_3785, eq_of_zmod_nnreal_lem_28 S aux_sym_3785,
    eq_of_zmod_lem_341 S (of_nnreal_lem_416 hγ hm tsub_le_self) (of_nnreal_lem_416 hγ' hm tsub_le_self) (of_nnreal_lem_416 hγ hm aux_sym_3785)
      (of_nnreal_lem_416 hγ' hm aux_sym_3785) (fun i μ _ => le_of_nnreal_lem_160 hε i μ) (fun i μ _ => le_of_nnreal_lem_160 hε i μ) hE v,
    eq_of_nnreal_lem_468 hγ hγ' hm, eq_of_nnreal_lem_468 hγ hγ' hm]
  ring

theorem dist_nnreal_of_zmod_lem_2 {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_23 S n m ε γ E₁ E₂ v) (zmodNnrealDef_23 S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * aux_decl_804 p γ γ' := by
  rw [eq_of_zmod_nnreal_lem_28 S hε, eq_of_zmod_nnreal_lem_28 S hε,
    AuxStruct209.dist_eq_of_zmod_lem_3 S (of_nnreal_lem_416 hγ hm tsub_le_self) (of_nnreal_lem_416 hγ hm hε)
      (of_nnreal_lem_416 hγ' hm tsub_le_self) (of_nnreal_lem_416 hγ' hm hε) hE v,
    eq_of_nnreal_lem_494 hγ hγ' hm, eq_of_nnreal_lem_494 hγ hγ' hm]
  ring

theorem dist_eq_of_zmod_nnreal_lem {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_5 S n m γ E₁ E₂ v) (zmodNnrealDef_5 S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * aux_decl_804 p γ γ' := by
  rw [eq_of_zmod_nnreal_lem_19, eq_of_zmod_nnreal_lem_19,
    AuxStruct209.dist_eq_of_zmod_lem_3 S (of_nnreal_lem_416 hγ hm le_rfl) (of_nnreal_lem_416 hγ hm zero_le)
      (of_nnreal_lem_416 hγ' hm le_rfl) (of_nnreal_lem_416 hγ' hm zero_le) hE v,
    eq_of_nnreal_lem_494 hγ hγ' hm, eq_of_nnreal_lem_494 hγ hγ' hm]
  push_cast
  ring

theorem sum_le_of_zmod_nnreal_lem_7 {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, AuxNs5741 p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, aux_sym_6129 u (zmodNnrealDef_23 S n m ε (γ i) E₁ E₂ v) ≤ aux_sym_6129 u (zmodNnrealDef_23 S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, eq_of_zmod_nnreal_lem_28 S hε, eq_zero_of_nnreal_lem_5, eq_zero_of_nnreal_lem_5, eq_zero_of_zmod_lem_4 S hE v,
      aux_eq_zero_lem_235]
  · have hs : ∀ i ∈ s, AuxNs5741 p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      eq_of_zmod_nnreal_lem_45 S (h a (Finset.mem_insert_self a s)) (AuxNs5741.aux_sym_39 hs) hm hε hE v]
    linarith [ih hs, aux_lem_27896 u (zmodNnrealDef_23 S n m ε (γ a) E₁ E₂ v) (zmodNnrealDef_23 S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem le_of_zmod_nnreal_lem_26 {γ γ' : ℝ → ℝ≥0} (hγ : AuxNs5741 p γ) (hγ' : AuxNs5741 p γ') (hm : m < n)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ aux_sym_6129 (zmodNnrealDef_5 S n m γ E₁ E₂ w) (zmodNnrealDef_5 S n m γ' E₁ E₂ v) := by
  rw [eq_of_zmod_nnreal_lem_19, eq_of_zmod_nnreal_lem_19]
  have h_step_42554 : ∀ i, ∀ μ ∈ aux_decl_165 p, aux_decl_945 m 0 γ i μ ≤ aux_decl_945 m 1 γ i μ := fun i μ _ => le_of_nnreal_lem_160 zero_le i μ
  have h_step_42131 : ∀ i, ∀ μ ∈ aux_decl_165 p, aux_decl_945 m 0 γ' i μ ≤ aux_decl_945 m 1 γ' i μ := fun i μ _ => le_of_nnreal_lem_160 zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [eq_of_zmod_lem_341 S (of_nnreal_lem_416 hγ hm le_rfl) (of_nnreal_lem_416 hγ' hm le_rfl) (of_nnreal_lem_416 hγ hm zero_le)
      (of_nnreal_lem_416 hγ' hm zero_le) h_step_42554 h_step_42131 hE w, eq_of_nnreal_lem_468 hγ hγ' hm, eq_of_nnreal_lem_468 hγ hγ' hm]
    have := le_of_nnreal_lem_163 (p := p) γ γ'
    positivity
  · rw [eq_of_zmod_lem_116 S (of_nnreal_lem_416 hγ hm le_rfl) (of_nnreal_lem_416 hγ' hm le_rfl) (of_nnreal_lem_416 hγ hm zero_le)
      (of_nnreal_lem_416 hγ' hm zero_le) h_step_42554 h_step_42131 hE hwv, eq_of_nnreal_lem_468 hγ hγ' hm, eq_of_nnreal_lem_468 hγ hγ' hm]
    have := le_of_nnreal_lem_163 (p := p) γ γ'
    positivity

end aux_sym_9833.Cone
