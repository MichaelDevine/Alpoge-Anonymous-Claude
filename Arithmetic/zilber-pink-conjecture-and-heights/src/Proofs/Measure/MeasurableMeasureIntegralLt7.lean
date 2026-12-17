module
public import Proofs.Measure.MeasurableMeasureIntegral108
public import Proofs.Measure.MeasurableMeasureFinsetLe2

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

theorem aux_lt_lem_227 (hW : auxDef_5356) {μ : ℝ} (h : μ ∈ aux_decl_165 p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem aux_le_lem_8580 (hW : auxDef_5356) {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : aux_sym_9676 U μ ≤ (p : ℝ≥0) := by
  unfold aux_sym_9676
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (aux_lt_lem_227 hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(aux_lt_lem_227 hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurable_lem_170 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (aux_sym_9676 U) :=
  measurable_real_toNNReal.indicator hU

private theorem of_measurable_nnreal_lem_15 {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    AuxNs5949 n (auxDef_5939 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold auxDef_5939; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold auxDef_5939; funext μ; simp [show ¬ m < j by omega]

theorem of_measurable_nnreal_lem_19 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : AuxNs5949 n (nnrealDef_63 U m ε) ∧ AuxNs5949 n (nnrealDef_76 U m ε) := by
  have hg := measurable_lem_170 hU
  have hb := aux_le_lem_8580 hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold nnrealDef_63; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold nnrealDef_63; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold nnrealDef_63; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold nnrealDef_63; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold nnrealDef_76; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold nnrealDef_76; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold nnrealDef_76; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold nnrealDef_76; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem eq_of_nnreal_lem_292 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ aux_decl_165 p, γ μ = 0) : aux_sym_9833.aux_sym_23 p γ = γ := by
  funext μ
  unfold aux_sym_9833.aux_sym_23
  by_cases hμ : μ ∈ aux_decl_165 p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem aux_eq_zero_lem_1483 {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : aux_sym_9676 U μ = 0 := by
  unfold aux_sym_9676
  exact Set.indicator_of_notMem h _

theorem eq_of_nnreal_lem_106 (γ : ℝ → ℝ≥0) (c : ℝ≥0) : integralPrimeNnrealDef p (c • γ) (c • γ) = (c : ℝ) ^ 2 * integralPrimeNnrealDef p γ γ := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem aux_eq_zero_lem_2140 : integralPrimeNnrealDef p 0 0 = 0 := by
  unfold integralPrimeNnrealDef
  simp

theorem finset_sum_lem_17 {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem nnreal_lt_lem_28 (hUI : U ⊆ aux_decl_165 p) (i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_63 U m ε i)) (aux_sym_9833.aux_sym_23 p (nnrealDef_63 U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have aux_sym_6589 : ∀ μ ∉ aux_decl_165 p, nnrealDef_63 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold nnrealDef_63; split_ifs <;> simp [aux_eq_zero_lem_1483 this]
  rw [eq_of_nnreal_lem_292 aux_sym_6589]
  unfold nnrealDef_63
  split_ifs
  · ring
  · rw [eq_of_nnreal_lem_106]
  · rw [aux_eq_zero_lem_2140]; ring

theorem aux_lt_lem_93 (hUI : U ⊆ aux_decl_165 p) (i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_76 U m ε i)) (aux_sym_9833.aux_sym_23 p (nnrealDef_76 U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have aux_sym_6589 : ∀ μ ∉ aux_decl_165 p, nnrealDef_76 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold nnrealDef_76; split_ifs <;> simp [aux_eq_zero_lem_1483 this]
  rw [eq_of_nnreal_lem_292 aux_sym_6589]
  unfold nnrealDef_76
  split_ifs
  · ring
  · rw [eq_of_nnreal_lem_106]
  · rw [aux_eq_zero_lem_2140]; ring

theorem aux_le_lem_3543 (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : nnrealDef_76 U m ε i μ ≤ nnrealDef_63 U m ε i μ := by
  unfold nnrealDef_76 nnrealDef_63
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem nnreal_of_measurable_zmod_lem (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (k • zmodNnrealDef_14 S n (nnrealDef_63 U m ε) (nnrealDef_76 U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
  have aux_sym_3785 : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := of_measurable_nnreal_lem_19 hW hU hUI hm ε aux_sym_3785
  have hle : ∀ i, ∀ μ ∈ aux_decl_165 p, nnrealDef_76 U m ε i μ ≤ nnrealDef_63 U m ε i μ := fun i μ _ => aux_le_lem_3543 hε i μ
  rw [aux_eq_lem_14871, mul_pow, ← aux_sym_2604, eq_of_zmod_lem_341 S hb hb he he hle hle hE s]
  unfold aux_decl_156
  simp_rw [nnreal_lt_lem_28 hUI, aux_lt_lem_93 hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, finset_sum_lem_17 hm, finset_sum_lem_17 hm]
  ring

theorem eq_zero_of_zmod_finset_lem_2 (N : Finset (OnePoint (ZMod p))) : aux_sym_3839 N (fun _ => 0) = 0 :=
  le_antisymm ((sum_le_lem_209 N _).trans (by simp)) zero_le

theorem card_sum_lt_lem_5 (hW : auxDef_5356) (hUI : U ⊆ aux_decl_165 p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (1 / 2) * (∑ _v ∈ N, ((auxDef_5939 (m + 1) (aux_sym_9676 U) i μ : ℝ) + (auxDef_5939 m (aux_sym_9676 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (zmodNnrealFinsetDef_25 N ((fun _ => auxDef_5939 (m + 1) (aux_sym_9676 U)) - fun _ => auxDef_5939 m (aux_sym_9676 U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (aux_sym_9676 U μ : ℝ) ^ 2 := by
  have hμ1 := (aux_lt_lem_227 hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold zmodNnrealFinsetDef_25 auxDef_5939
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : aux_sym_9676 U μ = μ.toNNReal := by unfold aux_sym_9676; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, eq_zero_of_zmod_finset_lem_2, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (card_lt_lem_24 (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [aux_sym_10664] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [eq_zero_of_zmod_finset_lem_2]
  · have hg : aux_sym_9676 U μ = 0 := aux_eq_zero_lem_1483 hU
    split_ifs <;> simp [hg, eq_zero_of_zmod_finset_lem_2]

private theorem measurable_lem_160 (hW : auxDef_5356) : MeasurableSet (aux_decl_165 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem card_le_of_measurable_zmod_lem_2 (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hb : AuxNs5949 n (auxDef_5939 (m + 1) (aux_sym_9676 U)) := of_measurable_nnreal_lem_15 hm (measurable_lem_170 hU) (aux_le_lem_8580 hW hUI)
  have he : AuxNs5949 n (auxDef_5939 m (aux_sym_9676 U)) := of_measurable_nnreal_lem_15 hm.le (measurable_lem_170 hU) (aux_le_lem_8580 hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ := by
    intro _ i μ _
    unfold auxDef_5939
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := integral_finset_le_of_zmod_lem_3 S (N := N) (a := fun _ => auxDef_5939 (m + 1) (aux_sym_9676 U)) (c := fun _ => auxDef_5939 m (aux_sym_9676 U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_29309 hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => aux_sym_9332 g) s
  have h_step_41930 := measurable_lem_160 (p := p) hW
  have hint : ∀ i, ∫ μ in aux_decl_165 p, ((1 / 2) * (∑ _v ∈ N, ((auxDef_5939 (m + 1) (aux_sym_9676 U) i μ : ℝ) + (auxDef_5939 m (aux_sym_9676 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (zmodNnrealFinsetDef_25 N ((fun _ => auxDef_5939 (m + 1) (aux_sym_9676 U)) - fun _ => auxDef_5939 m (aux_sym_9676 U)) i μ : ℝ) ^ 2) ∂measureEnnrealDef p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    intro i
    rw [setIntegral_congr_fun h_step_41930 fun μ hμ => card_sum_lt_lem_5 hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold integralPrimeNnrealDef
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [aux_eq_zero_lem_1483 fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) s) ^ 2
      = aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [aux_sym_4274]
    _ ≤ _ := key
    _ = _ := by
      simp only [AuxNs5099.aux_eq_zero_lem_2115]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, finset_sum_lem_17 hm]
      unfold aux_sym_2804
      simp

end aux_sym_9833.Cone
