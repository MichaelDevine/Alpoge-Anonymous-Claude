module

public import Proofs.Measure.MeasureMatrixSubmoduleLe2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

theorem integral_le_of_integrable_lem_2 {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (aux_sym_6713 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => aux_sym_6713 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def aux_sym_8456 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  aux_decl_369 (aux_sym_9362 K v) fun i => (y i).step (a - β i)

theorem aux_lt_lem_835 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    matrixCardDef_6 v y β a = aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [matrixCardDef_6, eq_of_matrix_lem_784, aux_sym_8456]

theorem aux_lem_28133 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (aux_sym_8456 v y β) :=
  fun _ _ h => aux_le_lem_24 _ fun i => (y i).anti (sub_le_sub_right h _)

theorem le_of_matrix_lem_31 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).aux_sym_139 (fun j => (v j i : K)) ≤ aux_sym_8456 v y β a :=
  le_of_matrix_lem_119 (aux_sym_9362 K v) (fun i => (y i).step (a - β i)) i

theorem aux_le_lem_8075 [DecidableEq ρ] (hm : M.aux_sym_127 = 1) {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v) {y : κ → M.F}
    {β sh : κ → ℝ} (h_step_45126 : ∀ β', aux_sym_1282 v y β + ∑ i, sh i * (β' i - β i) ≤ aux_sym_1282 v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (aux_sym_6713 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).aux_sym_139 (fun j => (v j k : K)) ≤ aux_sym_8456 v y β a)
    (h₂ : ∀ a, c < a → aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_8456 v y β a ⊔ ((y k).step (a - δ - β k)).aux_sym_139 fun j => (v j k : K)) -
      aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, aux_sym_8456 v y β' a ≤ aux_sym_8456 v y β a ⊔ ((y k).step (a - δ - β k)).aux_sym_139 fun j => (v j k : K) :=
    fun a => aux_le_lem fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (le_of_matrix_lem_31 v y β a i).trans le_sup_left
  have hint := integrable_lem_32 hm aux_sym_6589 y
  have key := integral_le_of_integrable_lem_2 ((hint β').sub (hint β)) hg aux_sym_6713 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := h_step_45126 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, aux_sym_1282, aux_sym_1282] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := aux_sym_3844.aux_le_lem_1915 ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, aux_lt_lem_835]
    linarith
  · have := aux_sym_3844.aux_le_lem_1915 (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, aux_lt_lem_835]
    linarith

structure AuxNs3880 [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = aux_decl_369 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ aux_sym_139 (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def nnrealDef_195 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def aux_sym_6661 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrix_lem_11 [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    matrixDef_298 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem matrix_lem_23 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace AuxNs3880
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : AuxNs3880 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ)
include h

theorem aux_le_lem_44 (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.aux_le_lem_44 ⟨k, hk⟩)

theorem aux_le_lem_4524 (i : Fin n) : aux_sym_139 (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_lem_109 (hm : M.aux_sym_127 = 1) :
    ∑ k, Sum.elim (fun j => aux_sym_3844.aux_sym_6360 ((y j).step (b j)))
      (fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)),
    Finset.sum_range_sub (fun i => aux_sym_3844.aux_sym_6360 (S i)), h.zero, h.last, matrix_sum_eq_lem_7, aux_sym_3844.aux_eq_lem_930, hm]
  ring

include hξ aux_sym_4395

theorem matrix_le_lem_14 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ aux_sym_8456 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a := by
  have h_step_26704 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine aux_le_lem fun j => le_trans ?_ (le_of_matrix_lem_31 _ _ _ a (.inl j))
    rw [matrix_lem_23]
    refine aux_lem_25864 _ ?_
    simp only [nnrealDef_195, aux_sym_6661, Sum.elim_inl, aux_sym_6440.aux_sym_10291 hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ h_step_26704]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (le_of_matrix_lem_31 _ _ _ a (.inr ⟨k, hk⟩)))
    refine aux_lem_25864 _ ?_
    simp only [nnrealDef_195, aux_sym_6661, Sum.elim_inr, aux_sym_6440.aux_sym_8603]
    rw [ite_eq_left (by linarith)]

variable (hm : M.aux_sym_127 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_step_45126 : ∀ β', aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) + ∑ i, sh i * (β' i - aux_sym_6661 n b ξ ϑ i) ≤
    aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) β')
include hm h_step_45126

theorem aux_le_lem_9688 (i : Fin n) : sh (.inr i) ≤ aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) := by
  have hC : 0 ≤ aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) := sub_nonneg.2 (aux_sym_3844.aux_le_lem_1915 (h.aux_le_lem_44 i))
  set C := aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) with h_step_29206
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' aux_sym_9233 => by
    by_cases h' : a' ≤ c
    · simp [h', aux_sym_9233.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := aux_le_lem_8075 hm (matrix_lem_11 v) h_step_45126 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) aux_sym_4395 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (aux_lem_25864 _ le_top).trans ((h.aux_le_lem_4524 i).trans (h.matrix_le_lem_14 hξ aux_sym_4395 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [nnrealDef_195, Sum.elim_inr, aux_sym_6440.aux_sym_8603, show aux_sym_6661 n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (aux_le_lem_5442 (h.matrix_le_lem_14 hξ aux_sym_4395 i.2.le (by linarith)) _).trans ?_
      rw [h_step_29206, h.succ i]
      exact le_rfl
    · rw [aux_sym_139, AuxStruct26.Sub.eq_of_matrix_lem_14, sup_bot_eq, sub_self]

theorem aux_le_lem_4324 (j : ρ) : sh (.inl j) ≤ aux_sym_3844.aux_sym_6360 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have h_step_26704 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (nnrealDef_195 n y ξ (.inl j)).step (a - aux_sym_6661 n b ξ ϑ (.inl j)) :=
    fun _ _ aux_sym_9233 => (nnrealDef_195 n y ξ (.inl j)).anti (sub_le_sub_right aux_sym_9233 _)
  have key := aux_le_lem_8075 hm (matrix_lem_11 v) h_step_45126 (.inl j)
    (g := fun a => aux_sym_3844.aux_sym_6360 ((nnrealDef_195 n y ξ (.inl j)).step (a - aux_sym_6661 n b ξ ϑ (.inl j))))
    (fun _ _ aux_sym_9233 => aux_sym_3844.aux_le_lem_1915 (hanti aux_sym_9233)) (fun _ => aux_sym_3844.aux_le_lem_9167 _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.matrix_le_lem_14 hξ aux_sym_4395 le_rfl ha))
    fun a _ => aux_le_lem_5003 _ (hanti (sub_le_self a zero_le_one)) (le_of_matrix_lem_31 _ _ _ a _)
  simp only [nnrealDef_195, aux_sym_6661, Sum.elim_inl, aux_sym_6440.aux_sym_10291 hξ] at key
  convert key using 3
  field_simp
  ring
end AuxNs3880

theorem tendsto_nhds_lem_296 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => aux_sym_3844.aux_sym_6360 (y.step (b - c / Real.exp t))) atTop (𝓝 (aux_sym_3844.aux_sym_6360 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ aux_sym_7861.tendsto_nhds_lem_204 hanti

end AuxNs2512
end aux_sym_4249
