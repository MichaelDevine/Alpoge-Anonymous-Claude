module

public import Proofs.Topology.FilterExpFinset4
public import Proofs.Topology.EventuallyFilterExpLe4
import Proofs.Finset.ExpLogFinset9
import Proofs.Finset.ExpFinsetCard8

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

private theorem exp_log_le_lem_98 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.log_exp x).symm.le.trans (Real.log_le_log (Real.exp_pos x) (Nat.le_ceil _))

private theorem exp_le_lem_218 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  nlinarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx, Real.add_one_le_exp 1]

private theorem eq_of_exp_lem_7 [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    aux_sym_156 E len ρ (fun _ => ⟨e, t⟩) = 1 := by
  rw [aux_sym_156, aux_eq_lem_8394]; simp [finset_aux]

private theorem exp_lem_60 (e : E) :
    AuxNs2818 (finset_aux (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) (aux_sym_156 E len ρ) :=
  have := Nonempty.intro e.1.1
  AuxNs2818.aux_lem_6773 (fun e : E => finset_aux (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) e

theorem aux_sym_8192 : Integral (aux_sym_156 E len ρ) := Integral.aux_sym_3244 fun _ => of_finset_lem_158 _

theorem aux_ne_zero_lem_617 (hE : E.Nonempty) : aux_sym_156 E len ρ ≠ 0 := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  exact Function.ne_iff.2
    ⟨_, (eq_of_exp_lem_7 ⟨p, hp⟩ ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩).trans_ne one_ne_zero⟩

theorem aux_le_lem_1417 (z) : |(aux_sym_156 E len ρ z : ℝ)| ≤ 1 := by
  by_cases h : aux_sym_156 E len ρ z = 0
  · simp [h]
  obtain ⟨i, x, rfl⟩ := aux_eq_lem_5582 h
  have := Nonempty.intro i.1.1
  rw [aux_sym_156, aux_eq_lem_8394]
  unfold finset_aux; split_ifs <;> simp

theorem exp_log_le_lem_97 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hc : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤
      #E * Real.exp (ρ / l + 1) := by
    push_cast [Fintype.card_sigma, Fintype.card_fin]
    calc _ ≤ ∑ _e : E, Real.exp (ρ / l + 1) := sum_le_sum fun e _ =>
          (exp_le_lem_218 (div_nonneg hρ (hl.trans_le (h e e.2)).le)).trans
            (Real.exp_le_exp.2 (by gcongr; exact h e e.2))
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [Real.log_natCast_nonneg #E, div_nonneg hρ hl.le]
  rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), add_assoc, Real.exp_add]
  exact hc.trans (by gcongr; exact Real.le_exp_log _)

theorem AuxStruct18.aux_lem_4866 (F : AuxStruct18 Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (aux_sym_2072 (aux_sym_156 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.aux_sym_189 _⟩
  obtain ⟨e, he, hm⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.aux_sym_1976 _ _) (hlen e he).le,
    fun e' aux_sym_7719 => (div_le_iff₀ (hlen e' aux_sym_7719)).1 (hm e' aux_sym_7719), fun ρ hρ => ?_⟩
  calc ρ * (F.d e.1 e.2 / len e) = F.d e.1 e.2 * (ρ / len e) := by ring
    _ ≤ F.d e.1 e.2 * Real.log (Fintype.card (Fin ⌈Real.exp (ρ / len e)⌉₊)) := by
      rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (exp_log_le_lem_98 _) (F.aux_sym_1976 _ _)
    _ = _ := (F.aux_eq_lem_4838 e.1 e.2 id).symm
    _ ≤ _ := F.aux_sym_81 (exp_lem_60 ⟨e, he⟩).aux_sym_81 id

theorem AuxStruct18.aux_le_lem_27 (F : AuxStruct18 Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (aux_sym_2072 (aux_sym_156 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  refine (F.aux_le_lem_613 (fun e : E => finset_aux (A := Fin ⌈Real.exp (ρ / len e)⌉₊) {e.1.1, e.1.2}) id
    (add_nonneg hρ hL) fun e => ?_).trans_eq (by rw [Fintype.card_coe])
  obtain ⟨h0, hL', hd⟩ := h e e.2
  rw [F.aux_eq_lem_4838, Fintype.card_fin]
  have := Real.log_le_log (Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.exp_pos _)))
    (exp_le_lem_218 (div_nonneg hρ h0.le))
  rw [Real.log_exp] at this
  calc _ ≤ len e * (ρ / len e + 1) := mul_le_mul hd this (Real.log_natCast_nonneg _) h0.le
    _ ≤ ρ + L := by rw [mul_add, mul_div_cancel₀ _ h0.ne']; linarith

theorem of_log_card_lem_3 {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ)
    (hE : E.Nonempty) (hρ : 0 < ρ) (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨
      (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    AuxNs2818 (aux_decl_662 en A) (aux_sym_9569 m (aux_sym_156 E len ρ)) := by
  obtain ⟨p, hp⟩ := hE
  have := Nonempty.intro p.1
  let N (e : Λ × Λ) : ℝ := ∑ w ∈ finsetDef_296 en e, Real.log (Fintype.card (A w))
  have hN e : 0 ≤ N e := sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hk (e : E) : N e ≤ ⌈len e * N e / ρ⌉₊ * (ρ / len e) := by
    have h0 := hlen e e.2
    calc N e = len e * N e / ρ * (ρ / len e) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  refine (of_finset_card_lem_11 A en E (fun e => ⌈len e * N e / ρ⌉₊) (fun e => ⌈Real.exp (ρ / len e)⌉₊)
    (fun w => (h w).imp_right And.left) fun e => exp_card_le_of_log_lem_4 A _ (hk e)).trans
    ((AuxNs2818.aux_decl_529 fun k => exp_lem_60 k.1).trans (of_card_lem_45
      (fun _ => ⟨⟨p, hp⟩, ⟨0, Nat.ceil_pos.2 (Real.exp_pos _)⟩⟩) (eq_of_exp_lem_7 _ _) ?_))
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hs : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) :=
    (sum_le_sum fun e _ => by
      rw [mul_sum]
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      simp [finsetDef_296] at hw
      rw [← hw.2]; exact ((h w).resolve_left hw.1).2).trans
    (sum_le_of_finset_lem_75 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
  have : (∑ e : E, (⌈len e * N e / ρ⌉₊ : ℝ)) ≤ m := by
    refine (sum_le_sum fun (e : E) _ => (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le).trans ?_
    rw [sum_add_distrib, ← sum_div, div_add' _ _ _ hρ.ne', div_le_iff₀ hρ]
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    linarith
  exact_mod_cast this

theorem eventually_filter_le_lem_27 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : AuxStruct18 Λ), F.val (aux_sym_2072 (B i) id) ≤ a i * F.val (aux_sym_2072 T₁ id) + c i * F.val (aux_sym_2072 T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ),
      ∑ i, a (ω i) ≤ α → ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ),
        (J : ℝ) ≤ Real.exp (η * j) ∧
        aux_decl_529 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          AuxNs3608 (Real.exp (r * (j + α + β))) (R t) (aux_sym_6806 (aux_sym_9569 α T₁) (aux_sym_9569 β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have hp i : ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, AuxNs2797 (K * Real.exp (η / 2 * n)) (H ^ n)
      (aux_sym_9569 n (B i)) (aux_sym_9569 n (aux_sym_6806 (aux_sym_9569 (a i) T₁) (aux_sym_9569 (c i) T₂))) := by
    have hT := aux_ne_zero_lem_132 (aux_sym_9249 h₁.2 (a i)) (aux_sym_9249 h₂.2 (c i))
    obtain ⟨m, ⟨J, aux_sym_5952, hr⟩, hm⟩ := ((AuxNs451.aux_lem_24432 hT (fun F => (h i F).trans_eq
      (by rw [F.mul _ _ _ (aux_sym_9249 h₁.2 _) (aux_sym_9249 h₂.2 _), F.pow, F.pow]))
      (half_pos hη)).and (eventually_gt_atTop 0)).exists
    exact AuxNs2797.aux_lem_542 hT (half_pos hη).le hm aux_sym_5952 hr
  choose K H hK hH h_step_31753 using hp
  refine ⟨∑ i, H i + aux_decl_269 T₁ + aux_decl_269 T₂, ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop
      (∏ i, K i)).mono fun j hj ω α β hα hβ => ?_⟩
  have h0 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => zero_le_one.trans (hH i)
  obtain ⟨J, R, aux_sym_5952, hs, hR⟩ := AuxNs2797.aux_decl_1013 h₁ h₂ (fun i n => (h_step_31753 i n).mono le_rfl
    (pow_le_pow_left₀ (zero_le_one.trans (hH i)) (single_le_sum (fun i _ =>
      zero_le_one.trans (hH i)) (mem_univ i)) n)) ω hα hβ
  have hb : (∑ i, H i) ^ j * (Real.exp (aux_decl_269 T₁ * α) * Real.exp (aux_decl_269 T₂ * β)) ≤
      Real.exp ((∑ i, H i + aux_decl_269 T₁ + aux_decl_269 T₂) * (j + α + β)) := by
    refine (mul_le_mul_of_nonneg_right (exp_le_lem_70 h0 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ α + β),
      mul_nonneg (aux_le_lem_2975 T₁) (by positivity : (0 : ℝ) ≤ j + β),
      mul_nonneg (aux_le_lem_2975 T₂) (by positivity : (0 : ℝ) ≤ j + α)]
  refine ⟨J, R, aux_sym_5952.trans ((mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq
    (by rw [Function.comp_apply, ← Real.exp_add]; ring_nf)), hs,
    fun t => ⟨(hR t).1.mono hb, fun x => ((hR t).2 x).trans hb⟩⟩

end aux_sym_4249
