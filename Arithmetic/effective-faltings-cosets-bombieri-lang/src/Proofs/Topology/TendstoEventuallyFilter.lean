module

public import Proofs.Topology.FilterExpFinset2
public import Proofs.Topology.EventuallyFilterExpLe2
import Proofs.Finset.ExpLogFinset
import Proofs.Finset.ExpFinsetCard4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxStruct2 AuxNs787

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def aux_sym_156 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  aux_sym_3244 (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => finset_aux {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem exp_nonempty_lem (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem exp_log_le_lem_98 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem exp_le_lem_218 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem exp_log_le_lem_29 {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (exp_le_lem_218 hx)

private theorem eq_of_exp_lem_7 [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    aux_sym_156 E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (aux_eq_lem_8394 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [finset_aux])

theorem aux_sym_8192 : Integral (aux_sym_156 E len ρ) := Integral.aux_sym_3244 fun _ => of_finset_lem_158 _

theorem aux_ne_zero_lem_617 (hE : E.Nonempty) : aux_sym_156 E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := exp_nonempty_lem (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (eq_of_exp_lem_7 ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem aux_le_lem_1417 (z) : |(aux_sym_156 E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : aux_sym_156 E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := aux_eq_lem_5582 hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [aux_sym_156, aux_eq_lem_8394, finset_aux]
  split_ifs <;> simp

theorem exp_log_le_lem_97 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have h_step_42058 : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (exp_le_lem_218 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := exp_nonempty_lem (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul h_step_42058.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem AuxStruct18.aux_lem_4866 (F : AuxStruct18 Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (aux_sym_2072 (aux_sym_156 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.aux_sym_189 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.aux_sym_1976 _ _) (hlen e he).le,
    fun e' aux_sym_7719 => (div_le_iff₀ (hlen e' aux_sym_7719)).1 (hmax e' aux_sym_7719), fun ρ _ => le_trans ?_ (F.aux_le_lem_919 _ id ⟨e, he⟩)⟩
  rw [F.aux_eq_lem_4838, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (exp_log_le_lem_98 _) (F.aux_sym_1976 _ _)

theorem AuxStruct18.aux_le_lem_27 (F : AuxStruct18 Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (aux_sym_2072 (aux_sym_156 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.aux_le_lem_613 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.aux_eq_lem_4838, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (exp_log_le_lem_29 (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem of_log_card_lem_3 {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    AuxNs2818 (aux_decl_662 en A) (aux_sym_9569 m (aux_sym_156 E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := exp_nonempty_lem (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ finsetDef_296 en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have h_step_10939 := of_finset_card_lem_11 A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => exp_card_le_of_log_lem_4 A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sum_le_of_finset_lem_75 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, aux_sym_8036, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left aux_sym_8036).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have h_step_12338 : ∀ e : E, AuxNs2818 (finset_aux {e.1.1, e.1.2}) (aux_sym_156 E len ρ) :=
    AuxNs2818.aux_lem_6773 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => finset_aux {e.1.1, e.1.2}
  refine (h_step_10939.trans (AuxNs2818.aux_decl_529 fun i => h_step_12338 i.1)).trans (of_card_lem_45 _ (eq_of_exp_lem_7 ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem eventually_filter_le_lem_27 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : AuxStruct18 Λ), F.val (aux_sym_2072 (B i) id) ≤ a i * F.val (aux_sym_2072 T₁ id) + c i * F.val (aux_sym_2072 T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        aux_decl_529 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          AuxNs3608 (Real.exp (r * (j + α + β))) (R t) (aux_sym_6806 (aux_sym_9569 α T₁) (aux_sym_9569 β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have aux_sym_600 : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, aux_sym_6806 (aux_sym_9569 (a i) T₁) (aux_sym_9569 (c i) T₂) ≠ 0 := fun i => aux_ne_zero_lem_132 (aux_sym_9249 h₁.2 _) (aux_sym_9249 h₂.2 _)
  have aux_sym_5406 : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, AuxNs2797 (K * Real.exp (η / 2 * n)) (H ^ n) (aux_sym_9569 n (B i))
      (aux_sym_9569 n (aux_sym_6806 (aux_sym_9569 (a i) T₁) (aux_sym_9569 (c i) T₂))) := fun i => by
    have h_step_35907 := AuxNs451.aux_lem_24432 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (aux_sym_9249 h₁.2 _) (aux_sym_9249 h₂.2 _), F.pow, F.pow]
      exact h i F) aux_sym_600
    obtain ⟨m, hm, J, aux_sym_5952, hres⟩ := ((eventually_gt_atTop 0).and h_step_35907).exists
    exact AuxNs2797.aux_lem_542 (h0 i) aux_sym_600.le hm aux_sym_5952 hres
  choose K H hK hH aux_sym_5406 using aux_sym_5406
  have h_step_8519 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have h_step_47210 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => h_step_8519 i
  have hl₁ := aux_le_lem_2975 T₁
  have hl₂ := aux_le_lem_2975 T₂
  refine ⟨∑ i, H i + aux_decl_269 T₁ + aux_decl_269 T₂, ?_⟩
  have h_step_37040 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop aux_sym_600)
  filter_upwards [h_step_37040.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (AuxNs2797.aux_decl_1013 h₁ h₂ (H := ∑ i, H i) (fun i n => (aux_sym_5406 i n).mono le_rfl
    (pow_le_pow_left₀ (h_step_8519 i) (single_le_sum (fun i _ => h_step_8519 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (exp_le_lem_70 h_step_47210 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have h_step_45916 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg h_step_47210 hα0, mul_nonneg h_step_47210 h_step_45916, mul_nonneg hl₁ hj0, mul_nonneg hl₁ h_step_45916, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end aux_sym_4249
