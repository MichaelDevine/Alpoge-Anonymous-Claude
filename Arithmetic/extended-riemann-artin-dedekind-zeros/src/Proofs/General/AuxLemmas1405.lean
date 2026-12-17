module
public import Proofs.Topology.ContinuousEq

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789

def aux_sym_7688 (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def auxDef_9541 (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def auxDef_5813 (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def auxDef_5754 (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - auxDef_9541 γ e) * auxDef_5813 e (aux_sym_7688 γ e) i + auxDef_9541 γ e * auxDef_5813 e (aux_sym_7688 γ e + 1) i

theorem aux_le_lem_5719 {γ e : ℝ} : 0 ≤ auxDef_9541 γ e ∧ auxDef_9541 γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem aux_eq_lem_13364 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (aux_sym_7688 γ e : ℝ) + auxDef_9541 γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold aux_sym_7688 auxDef_9541
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem aux_eq_lem_4820 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((aux_sym_7688 γ e : ℝ) + auxDef_9541 γ e) - 2 * e := by
  have aux_sym_7719 : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [aux_eq_lem_13364 hγ he, mul_add, h4]
  ring

theorem aux_eq_zero_lem_1421 {γ e : ℝ} {i : ℕ} (hi : aux_sym_7688 γ e ≤ i) : auxDef_5754 γ e i = 0 := by
  unfold auxDef_5754 auxDef_5813
  have hb : (aux_sym_7688 γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((aux_sym_7688 γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((aux_sym_7688 γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem aux_lem_13350 {γ e : ℝ} {j s : ℕ} (h : aux_sym_7688 γ e = j + s + 1) :
    auxDef_5754 γ e j =
      2 * e * ((1 - auxDef_9541 γ e) * (s : ℝ) ^ 2 + auxDef_9541 γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold auxDef_5754 auxDef_5813
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem aux_lem_13626 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : aux_sym_7688 γ e = i + s + 1) :
    aux_sym_8356 γ (auxDef_5754 γ e) i =
      2 * e * ((1 - auxDef_9541 γ e) * ((s : ℝ) + 1) ^ 2 + auxDef_9541 γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := aux_eq_lem_4820 hγ he
    have hb : (aux_sym_7688 γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show auxDef_5754 γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, aux_lem_13350 hs]
    linear_combination hg
  · show auxDef_5754 γ e k = _
    rw [aux_lem_13350 (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem aux_le_lem_8819 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : aux_sym_7688 γ e ≤ i) :
    aux_sym_8356 γ (auxDef_5754 γ e) i ≤ 2 * e * auxDef_9541 γ e := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  rcases i with _ | k
  · have aux_sym_989 : aux_sym_7688 γ e = 0 := by omega
    have hg := aux_eq_lem_4820                    hγ he
    rw [aux_sym_989] at hg
    push_cast at hg
    show auxDef_5754 γ e 0 + max γ 0 ≤        _
    rw [aux_eq_zero_lem_1421 hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show auxDef_5754 γ e k ≤ _
    by_cases hk : aux_sym_7688 γ e ≤ k
    · rw [aux_eq_zero_lem_1421 hk]
      exact mul_nonneg (by linarith) hy0
    · rw [aux_lem_13350 (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem aux_lem_1143 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : aux_sym_7688 γ e = i + s + 1) :
    max ((aux_sym_8356 γ (auxDef_5754 γ e) i + auxDef_5754 γ e i) / 2 - e) 0 =
      2 * e * ((1 - auxDef_9541 γ e) * ((s : ℝ) * (s + 1)) + auxDef_9541 γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  have h_step_25047 : 0 ≤ 1 - auxDef_9541 γ e := by linarith
  rw [aux_lem_13626 hγ he hs, aux_lem_13350 hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le h_step_25047) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem aux_lem_6720 {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : aux_sym_7688 γ e = i + s + 1) :
    max ((auxDef_5754 γ e i + auxDef_5754 γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - auxDef_9541 γ e) * (((s : ℝ) - 1) * s) + auxDef_9541 γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  have h_step_25047 : 0 ≤ 1 - auxDef_9541 γ e := by linarith
  rcases s with _ | t
  · rw [aux_lem_13350 (s := 0) hs, aux_eq_zero_lem_1421 (by omega : aux_sym_7688 γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [aux_lem_13350 hs,
      aux_lem_13350 (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le h_step_25047) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem aux_eq_lem_3115 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    aux_sym_153 γ e (auxDef_5754 γ e) = auxDef_5754 γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  show (max ((aux_sym_8356 γ (auxDef_5754 γ e) i + auxDef_5754 γ e i) / 2 - e) 0 +
      max ((auxDef_5754 γ e i + auxDef_5754 γ e (i + 1)) / 2 - e) 0) / 2 = auxDef_5754 γ e i
  rcases le_or_gt (aux_sym_7688 γ e) i with hib | hib
  · have hP := aux_le_lem_8819 hγ he hib
    have h_step_38403 : e * auxDef_9541 γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [aux_eq_zero_lem_1421 hib, aux_eq_zero_lem_1421 (by omega : aux_sym_7688 γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, aux_sym_7688 γ e = i + s + 1 := ⟨aux_sym_7688 γ e - i - 1, by omega⟩
    rw [aux_lem_1143 hγ he hs, aux_lem_6720 he hs, aux_lem_13350 hs]
    ring

theorem aux_le_lem_6477 {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ auxDef_5754 γ e i := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  have h_step_25047 : 0 ≤ 1 - auxDef_9541 γ e := by linarith
  unfold auxDef_5754 auxDef_5813
  exact add_nonneg (mul_nonneg h_step_25047 (by positivity)) (mul_nonneg hy0 (by positivity))

theorem aux_le_lem_5839 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * auxDef_5754 γ e i := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  have h_step_25047 : 0 ≤ 1 - auxDef_9541 γ e := by linarith
  have hg := aux_eq_lem_4820 hγ he
  rcases le_or_gt (aux_sym_7688 γ e) i with hib | hib
  · have hb : (aux_sym_7688 γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [aux_eq_zero_lem_1421 hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, aux_sym_7688 γ e = i + s + 1 := ⟨aux_sym_7688 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + auxDef_9541 γ e) := by
      linear_combination hg
    rw [aux_lem_13350 hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 h_step_25047)]

theorem aux_le_lem_7409 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * auxDef_5754 γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := aux_le_lem_5719 (γ := γ) (e := e)
  have hg := aux_eq_lem_4820 hγ he
  rcases le_or_gt (aux_sym_7688 γ e) i with hib | hib
  · rw [aux_eq_zero_lem_1421 hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, aux_sym_7688 γ e = i + s + 1 := ⟨aux_sym_7688 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + auxDef_9541 γ e) + 2 * e := by
      linear_combination hg
    rw [aux_lem_13350 hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (auxDef_9541 γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem aux_le_lem_7108 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : aux_sym_338 γ e N ≤ auxDef_5754 γ e := by
  induction N with
  | zero => exact fun i => aux_le_lem_6477 he i
  | succ n ih =>
    have hs : aux_sym_338 γ e (n + 1) = aux_sym_153 γ e (aux_sym_338 γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc aux_sym_153 γ e (aux_sym_338 γ e n) ≤ aux_sym_153 γ e (auxDef_5754 γ e) := aux_le_lem_109 le_rfl ih
      _ = auxDef_5754 γ e := aux_eq_lem_3115 hγ he

theorem aux_eq_zero_lem_305 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : aux_sym_7688 γ e ≤ i) : aux_sym_338 γ e N i = 0 :=
  le_antisymm ((aux_le_lem_7108 hγ he N i).trans (aux_eq_zero_lem_1421 hi).le) (aux_le_lem_8776 γ e N i)

theorem aux_eq_zero_lem_238 {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    aux_sym_338 γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [aux_eq_zero_lem_623 hγ he.le N]
  · exact aux_eq_zero_lem_305 hγ.le he N (Nat.floor_le_of_le hi)

end aux_sym_9833.AuxNs38
