module

public import Proofs.ZMod.ZmodNnrealFinsetEq3

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section Char
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_lem_11969 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (wi : ℤ)
    (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.auxDef_2378 a X' π := by
    rw [aux_lem_1198, ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.auxDef_11200 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [aux_eq_lem_1656, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.auxDef_11200 a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold aux_sym_6449.auxDef_11200 at hk
  unfold aux_sym_6449.auxDef_2378 at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section h_step_21692
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem eq_of_zmod_lem_103 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (wi : ℤ)
    (x : Box (e.aux_sym_4055 a q)) (y : Box q)
    (aux_sym_10764 : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.aux_sym_4055 a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (aux_sym_8526 : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (aux_bijective_lem_29 e ha wi).2 y
  congr 1
  have aux_sym_4153 : 0 < a := ha.1
  have aux_sym_1515 : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [aux_sym_10764 π]
        obtain ⟨k, hk⟩ := aux_lem_11969 e ha wi x₀ π
        have hN : ((e.aux_sym_4055 a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [aux_sym_8636]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.aux_sym_4055 a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.aux_sym_4055 a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, aux_lem_1198, ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha x₀ π)]
        unfold aux_sym_6449.auxDef_2378
        rw [Nat.mul_add_div aux_sym_4153, Nat.div_eq_of_lt (Nat.mod_lt _ aux_sym_4153), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [aux_sym_8526 j, zmod_eq_lem_189]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (aux_eq_lem_7825 e a q j))
  funext α
  exact ZMod.val_injective _ (aux_sym_1515 α)

end h_step_21692

section Sum
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_eq_lem_9984 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (wi : ℤ)
    (c : Box (e.aux_sym_4055 a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold aux_sym_6449.auxDef_13210
  rw [mul_comm]
  exact Int.ediv_mul_cancel (aux_lem_11969 e ha wi c π)

theorem aux_eq_lem_5808 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)]
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a q) (h_step_26397 : e.AuxNs1035 a Q) (h_step_3981 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.aux_sym_4055 a Q)) (c : Box (e.aux_sym_4055 a q)) (hno : ∀ π, e.auxDef_2378 a b π + e.auxDef_2378 a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (auxDef_2243 e 0 (fun π => (a : ℤ) * q (e.up π) * e.auxDef_13210 a wi c π)
      (auxDef_2243 e 1 (auxDef_2687 e a b c) (zmodDef_292 b c))) = zmodDef_292 (e.ex a wi b) (e.ex a wi c) := by
  have aux_sym_4153 : 0 < a := ha.1
  have h_step_42629 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.auxDef_2378 a b π := fun π => by
    rw [aux_lem_1198, ZMod.val_natCast_of_lt (aux_lt_lem_692 e h_step_26397 b π)]
  have h_step_18364 : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.auxDef_2378 a c π := fun π => by
    rw [aux_lem_1198, ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha c π)]
  have h_step_51923 : ∀ π, (zmodDef_292 (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.auxDef_2378 a b π + e.auxDef_2378 a c π := fun π => by
    unfold zmodDef_292
    rw [ZMod.val_add, ZMod.val_natCast, h_step_42629, h_step_18364, Nat.mod_eq_of_lt ((aux_lt_lem_692 e ha c π).trans_le (h_step_3981 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply eq_of_zmod_lem_103 e h_step_26397 wi
  · intro π
    set N := e.aux_sym_4055 a Q (e.up π) with h_step_50861
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [h_step_50861, aux_sym_8636]; push_cast; ring
    rw [aux_eq_lem_2386, aux_eq_lem_2386, if_pos rfl, if_neg (by decide), h_step_51923 π]
    unfold zmodDef_292
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (h_step_3981 _))]
    have aux_sym_514 := aux_eq_lem_9984 e ha wi c π
    obtain ⟨k₁, hk₁⟩ := aux_lem_11969 e h_step_26397 wi b π
    rw [h_step_42629] at hk₁
    rw [h_step_18364] at aux_sym_514
    rw [aux_sym_514]
    set aux_sym_9422 := Q (e.up π)
    set h_step_45362 := (e.ex (q := Q) a wi b (e.up π)).val
    set h_step_43174 := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((h_step_45362 + h_step_43174) % aux_sym_9422 : ℕ) : ℤ) = (h_step_45362 : ℤ) + h_step_43174 - aux_sym_9422 * (((h_step_45362 + h_step_43174) / aux_sym_9422 : ℕ) : ℤ) := by
      have := Nat.mod_add_div (h_step_45362 + h_step_43174) aux_sym_9422
      push_cast
      linarith [show ((h_step_45362 + h_step_43174 : ℕ) : ℤ) = ((h_step_45362 + h_step_43174) % aux_sym_9422 : ℕ) + aux_sym_9422 * (((h_step_45362 + h_step_43174) / aux_sym_9422 : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((h_step_45362 + h_step_43174) / aux_sym_9422 : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold aux_sym_6449.auxDef_2378 at h1
    rw [h_step_51923 π, aux_eq_lem_4607, aux_eq_lem_4607, if_neg (by decide), if_pos rfl]
    unfold zmodDef_292 auxDef_2687 aux_sym_6449.auxDef_2378
    set M := e.aux_sym_4055 a Q (e.lo π) with h_step_20107
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := h_step_26397.2 π
      rw [h_step_20107, aux_sym_1770, hm, Nat.mul_div_cancel_left _ aux_sym_4153]
    have h_step_44009 : e.aux_sym_4055 a q (e.lo π) ≤ M := by
      rw [h_step_20107, aux_sym_1770, aux_sym_1770]
      exact Nat.div_le_div_right (h_step_3981 _)
    set aux_sym_7015 := (b (e.lo π)).val
    set aux_sym_9098 := (c (e.lo π)).val
    set aux_sym_8628 := (b (e.up π)).val % a
    set aux_sym_4416 := (c (e.up π)).val % a
    have h_step_22665 : aux_sym_9098 < M := (ZMod.val_lt _).trans_le h_step_44009
    have hsum := Nat.div_add_mod (aux_sym_8628 + aux_sym_4416) a
    have hlt : aux_sym_7015 + aux_sym_9098 + (aux_sym_8628 + aux_sym_4416) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (aux_sym_7015 + aux_sym_9098 + (aux_sym_8628 + aux_sym_4416) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (aux_sym_7015 + aux_sym_9098 + (aux_sym_8628 + aux_sym_4416) / a) + (aux_sym_8628 + aux_sym_4416) % a = a * aux_sym_7015 + aux_sym_8628 + (a * aux_sym_9098 + aux_sym_4416) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_22665,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * aux_sym_7015 + aux_sym_8628 + (a * aux_sym_9098 + aux_sym_4416) = a * (aux_sym_7015 + aux_sym_9098 + (aux_sym_8628 + aux_sym_4416) / a) + (aux_sym_8628 + aux_sym_4416) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div aux_sym_4153, Nat.div_eq_of_lt (Nat.mod_lt _ aux_sym_4153), add_zero]
  · intro j
    rw [aux_eq_lem_14732, aux_eq_lem_14732]
    unfold zmodDef_292
    rw [zmod_eq_lem_189, zmod_eq_lem_189, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (aux_eq_lem_7825 e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (aux_eq_lem_7825 e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = aux_sym_5049 at hc ⊢
    rw [aux_eq_lem_7825 e a Q j, Nat.mod_eq_of_lt (hc.trans_le (h_step_3981 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (h_step_3981 _))]

end Sum

end aux_sym_10207.aux_sym_5838.AuxNs6233
