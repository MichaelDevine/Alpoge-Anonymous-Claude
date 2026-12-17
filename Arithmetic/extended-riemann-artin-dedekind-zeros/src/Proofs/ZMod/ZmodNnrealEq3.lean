module

public import Proofs.ZMod.ZmodNnreal5

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

variable {σ Pl h_step_43816 : Type} (e : aux_sym_6449 Pl h_step_43816 σ)
  {Q' : σ → ℕ}

theorem aux_eq_lem_2386 (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    auxDef_2243 e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [auxDef_2243, aux_sym_6449.up]

theorem aux_eq_lem_4607 (c : Pl → ℤ) (b : Box Q') (π : Pl) : auxDef_2243 e 0 c b (e.lo π) = b (e.lo π) := by
  simp [auxDef_2243, aux_sym_6449.lo]

theorem aux_eq_lem_14732 (c : Pl → ℤ) (b : Box Q') (i : h_step_43816) :
    auxDef_2243 e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [auxDef_2243]

theorem aux_eq_lem_7698 (c c' : Pl → ℤ) (b : Box Q') :
    auxDef_2243 e 0 c (auxDef_2243 e 0 c' b) = auxDef_2243 e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show auxDef_2243 e 0 c (auxDef_2243 e 0 c' b) (e.up π) = auxDef_2243 e 0 (c + c') b (e.up π)
      rw [aux_eq_lem_2386, aux_eq_lem_2386, aux_eq_lem_2386, Pi.add_apply, Int.cast_add]
      abel
    · show auxDef_2243 e 0 c (auxDef_2243 e 0 c' b) (e.lo π) = auxDef_2243 e 0 (c + c') b (e.lo π)
      rw [aux_eq_lem_4607, aux_eq_lem_4607, aux_eq_lem_4607]
  · rw [aux_eq_lem_14732, aux_eq_lem_14732, aux_eq_lem_14732]

theorem aux_eq_lem_6382 (b : Box Q') : auxDef_2243 e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [auxDef_2243]
  split <;> simp

theorem aux_bijective_lem_17 (c : Pl → ℤ) : Function.Bijective (auxDef_2243 (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨auxDef_2243 e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [aux_eq_lem_7698, neg_add_cancel, aux_eq_lem_6382]
  · rw [aux_eq_lem_7698, add_neg_cancel, aux_eq_lem_6382]

theorem zmod_eq_lem_72 {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section auxDef_7971
variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : aux_sym_6449 Pl h_step_43816 σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem aux_sym_8636 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.aux_sym_4055 a q (e.up π) = a * q (e.up π) := by
  simp [aux_sym_6449.aux_sym_4055, aux_sym_6449.up]

theorem aux_eq_lem_15786 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.aux_sym_4055 a Q)) (π : Pl) : e.auxDef_2378 a (auxDef_2243 e 0 c b) π = e.auxDef_2378 a b π := by
  unfold aux_sym_6449.auxDef_2378
  rw [aux_eq_lem_4607, aux_eq_lem_2386, zmod_eq_lem_72 ⟨Q (e.up π), aux_sym_8636 e a Q π⟩ _ (hc π)]

def auxDef_12617 : Fin 3 → ℤ := ![0, 1, -1]

theorem aux_le_lem_4279 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (aux_sym_4153 : 1 ≤ a)
    (aux_sym_2090 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn)
    (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J) (c : Box (e.aux_sym_4055 a q)) (π : Pl) :
    -1 ≤ e.auxDef_13210 a wi c π ∧ e.auxDef_13210 a wi c π ≤ 1 := by
  unfold aux_sym_6449.auxDef_13210
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with h_step_53363
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with h_step_37235
  set L : ℤ := ((c (e.up π)).val : ℤ) with h_step_30822
  have hY : Y < q (e.up π) := by rw [h_step_53363]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [h_step_37235]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (aux_sym_8636 e a q π)
    rw [h_step_30822]; exact_mod_cast h1
  have h_step_33655 : 0 ≤ Y := by rw [h_step_53363]; positivity
  have h_step_54353 : 0 ≤ X := by rw [h_step_37235]; positivity
  have h_step_14704 : 0 ≤ L := by rw [h_step_30822]; positivity
  have h_step_22354 : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_38824 : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have h_step_55049 : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have h_step_37706 : (0 : ℝ) ≤ X := by exact_mod_cast h_step_54353
    have h_step_49636 : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
    have h_step_53532 : (1 : ℝ) ≤ a := by exact_mod_cast aux_sym_4153
    have h_step_6292 : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have h_step_53355 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast h_step_22354
    have h_step_32671 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := aux_sym_3898 π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) h_step_32671]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast h_step_38824
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast aux_sym_4153
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with h_step_16601
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with h_step_3918
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [h_step_16601]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast aux_sym_4153)
    rw [h_step_3918]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [h_step_3918]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem aux_eq_lem_2268 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (aux_sym_4153 : 1 ≤ a)
    (aux_sym_2090 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_step_38948 : 1 ≤ Hn)
    (aux_sym_3898 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (aux_sym_5952 : 4 ≤ J) (c : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.auxDef_13210 a wi c π = auxDef_12617 (e.aux_sym_9978 a wi c π) := by
  obtain ⟨h1, h2⟩ := aux_le_lem_4279 e aux_sym_4153 aux_sym_2090 hw hwH h_step_38948 aux_sym_3898 aux_sym_5952 c π
  unfold aux_sym_6449.aux_sym_9978
  split_ifs with h0 h_step_48525
  · simp [auxDef_12617, h0]
  · simp [auxDef_12617, h_step_48525]
  · simp [auxDef_12617]; omega

end auxDef_7971

end aux_sym_10207.aux_sym_5838.AuxNs6233.ZmodNnrealNs4
