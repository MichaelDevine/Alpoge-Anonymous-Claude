module

public import Proofs.Topology.EventuallyFilterExp5

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs787

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev aux_sym_5949 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def finsetDef_409 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × aux_sym_5949 E len (ρ i)) → ℚ :=
  aux_sym_3244 (X := fun i p => (Fin a → A i p) × aux_sym_5949 E len (ρ i)) fun i =>
    aux_sym_6806 (aux_sym_9569 a (ℓ i)) (aux_sym_156 E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem aux_lem_26500 (h : ∀ i, Integral (ℓ i)) : Integral (finsetDef_409 E len ℓ a ρ) :=
  Integral.aux_sym_3244 fun i => ((h i).aux_sym_9569 a).aux_sym_6806 aux_sym_8192

theorem aux_ne_zero_lem_1093 [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    finsetDef_409 E len ℓ a ρ ≠ 0 :=
  (AuxNs2818.aux_lem_6773 _ i).aux_sym_81.aux_sym_356 (aux_ne_zero_lem_132 (aux_sym_9249 h a) (aux_ne_zero_lem_617 hE))

theorem exp_sum_le_lem_7 [Nonempty Λ] (z) :
    |(finsetDef_409 E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, aux_decl_269 (ℓ i)) * a) := by
  by_cases hz : finsetDef_409 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := aux_eq_lem_5582 hz
  rw [finsetDef_409, aux_eq_lem_8394, aux_sym_6806, Rat.cast_mul, abs_mul]
  calc _ ≤ aux_decl_269 (aux_sym_9569 a (ℓ i)) * 1 :=
        mul_le_mul (aux_le_lem_10656 _ _) (aux_le_lem_1417 _) (abs_nonneg _) (aux_le_lem_2975 _)
    _ ≤ _ := (mul_one _).trans_le ((exp_le_lem_354 a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => aux_le_lem_2975 (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem log_card_le_lem_26 {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × aux_sym_5949 E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × aux_sym_5949 E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (aux_sym_5949 E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_5949 E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (exp_log_le_lem_97 (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((exp_le_lem_70 (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact exp_le_lem_216 _

theorem log_card_le_lem_86 (F : AuxStruct18 Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (aux_sym_2072 (ℓ i) id) + ρ i ≤ Γ) :
    F.val (aux_sym_2072 (finsetDef_409 E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.aux_sym_342 (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.aux_le_lem_613 _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.aux_sym_351 _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.aux_le_lem_27 (hρ i).1 hL hE, (hρ i).2]

theorem aux_le_lem_4510 (f : AuxStruct18 Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (aux_sym_2072 (ℓ i) id) + f.val (aux_sym_2072 (aux_sym_156 E len (ρ i)) id) ≤
      f.val (aux_sym_2072 (finsetDef_409 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (aux_sym_9249 h a) (aux_ne_zero_lem_617 hE)]
  exact f.aux_le_lem_919 (fun i => aux_sym_6806 (aux_sym_9569 a (ℓ i)) (aux_sym_156 E len (ρ i))) id i

theorem exp_log_ne_zero_lem_10 [Nonempty Λ] (F : AuxStruct18 Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (aux_sym_2072 (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (aux_sym_2072 b id) ≤ Γ + c ∧
        ∀ f : AuxStruct18 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (aux_sym_2072 (ℓ i) id) + (Γ - a * F.val (aux_sym_2072 (ℓ i) id)) * s ≤
            f.val (aux_sym_2072 b id) := by
  obtain ⟨e₀, he₀, aux_sym_2099⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.aux_sym_342 (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, aux_decl_269 (ℓ i) := sum_nonneg fun i _ => aux_le_lem_2975 (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ h_step_55945 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.aux_sym_189 _)).trans (h_step_55945 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (aux_sym_2072 (ℓ i) id) ∧ Γ - a * F.val (aux_sym_2072 (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [h_step_55945 i], by linarith [mul_nonneg a.cast_nonneg (F.aux_sym_189 (aux_sym_2072 (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, finsetDef_409 E len ℓ a fun i => Γ - a * F.val (aux_sym_2072 (ℓ i) id),
    aux_lem_26500 hℓ, aux_ne_zero_lem_1093 hE h₀, ?_, fun z => (exp_sum_le_lem_7 z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => log_card_le_lem_26 hl₀ (fun e he => aux_sym_2099 e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (log_card_le_lem_86 F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, aux_sym_6589⟩ := f.aux_lem_4866 hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [aux_sym_6589 _ (hρ i).1,
        aux_le_lem_4510 (len := len) (a := a) (ρ := fun i => Γ - a * F.val (aux_sym_2072 (ℓ i) id)) f hE hi]⟩

end Liouville

end aux_sym_4249
