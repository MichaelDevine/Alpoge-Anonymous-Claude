module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ExpLogNs30

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

set_option maxHeartbeats 800000 in
theorem log_le_lem_85 {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)]
    (ha : e.AuxNs1035 a q) (aux_sym_2090 : a ≤ 2) {Hn lo U : ℝ} (h_step_38948 : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.aux_sym_4055 a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (h_step_12397 : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.aux_sym_4055 a Q₀ α)),
      e.AuxNs1035 a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.aux_sym_4055 a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.aux_sym_4055 a Q₀ α) ∧ Real.log (e.aux_sym_4055 a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have aux_sym_4786 : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have h_step_13249 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have h_step_52488 : (a:ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
  have h_step_4532 : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have h_step_54343 : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have h_step_8187 : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have aux_sym_1386 : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (h_step_12397 β).2
    have hQp : (0:ℝ) < Q' β := by linarith [h_step_8187 β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have h_step_14865 : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have h_step_45997 : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have h_step_17395 : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left h_step_14865 h_step_45997
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 h_step_17395
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have h_step_35306 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [h_step_8187 β]) h1
    refine ⟨le_trans (h_step_12397 β).1 (Real.log_le_log (by linarith [h_step_8187 β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have aux_sym_8636 : ∀ (r : σ → ℕ) (π : Pl), e.aux_sym_4055 a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]
  have aux_sym_1770 : ∀ (r : σ → ℕ) (π : Pl), e.aux_sym_4055 a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.lo]
  have h_step_43899 : ∀ (r : σ → ℕ) (j : h_step_43816), e.aux_sym_4055 a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [aux_sym_6449.aux_sym_4055]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have aux_sym_446 : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [h_step_8187 β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, h_step_38679⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have h_step_49834 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [h_step_38679]; simp [aux_sym_6449.up]
  have h_step_18382 : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [h_step_38679]; simp [aux_sym_6449.lo]
  have h_step_43927 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [h_step_38679]; simp
  have aux_sym_3246 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.aux_sym_4055 a Q₀ α ∧ (e.aux_sym_4055 a Q₀ α : ℝ) ≤ Real.exp U := by
    have aux_sym_10764 : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.aux_sym_4055 a Q₀ (e.up π) ∧
        (e.aux_sym_4055 a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [aux_sym_8636] at h
      push_cast at h
      rw [aux_sym_8636, h_step_49834]
      push_cast
      have h_step_37183 := h_step_8187 (e.up π)
      have hQl := h_step_8187 (e.lo π)
      have h_step_21150 := aux_sym_446 (e.up π)
      have h_step_3213 := hcu (e.up π)
      have h_step_46053 := hcu (e.lo π)
      have aux_sym_6653 : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have h_step_38262 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have h_step_43626 : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have h_step_27260 : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have aux_sym_5336 := (key _ (by linarith) (hbound (e.up π))).1
      have aux_sym_5555 := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have h_step_1239 : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.aux_sym_4055 a Q₀ (e.lo π) ∧
        (e.aux_sym_4055 a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [aux_sym_1770, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [aux_sym_1770, h_step_18382, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := h_step_8187 (e.lo π)
      have h_step_21150 := aux_sym_446 (e.lo π)
      have h_step_3213 := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have h_step_43626 : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have aux_sym_5336 := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, h_step_21150, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have aux_sym_8526 : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.aux_sym_4055 a Q₀ (e (Sum.inr j)) ∧
        (e.aux_sym_4055 a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [h_step_43899] at h
      rw [h_step_43899, h_step_43927]
      have hQl := h_step_8187 (e (Sum.inr j))
      have h_step_21150 := aux_sym_446 (e (Sum.inr j))
      have h_step_3213 := hcu (e (Sum.inr j))
      have h_step_43626 : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have aux_sym_5336 := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, h_step_21150, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact aux_sym_10764 π
      · exact hlo π
    · exact aux_sym_8526 j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (aux_sym_3246 α).1,
    fun α => h_step_35306 _ α (aux_sym_3246 α).2.1 (aux_sym_3246 α).2.2.1, fun α => (aux_sym_3246 α).2.2.2.1,
    fun α => h_step_35306 _ α (by nlinarith [(aux_sym_3246 α).2.2.2.1, h_step_8187 α]) (aux_sym_3246 α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [aux_sym_1386 α]) hs) (aux_sym_3246 α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.aux_sym_4055 a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [h_step_8187 α]) (by linarith)) (aux_sym_3246 α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [h_step_18382]; exact dvd_mul_right a _
  · rw [h_step_18382, h_step_49834, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end aux_sym_10207.aux_sym_5838.ExpLogNs30
