module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureZmodNnrealLe9
import Proofs.ZMod.ZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_25377 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : aux_sym_1797 → Box q} (hX : AuxNs2909 X) (α : σ) :
    AuxNs2909 fun o => X o α := by
  exact ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := fun β o => X o β)).mp hX).1 α

theorem aux_lem_28446 (e : aux_sym_6449 Unit Empty σ) : ¬ e.auxDef_12998 (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [aux_sym_6449.up, aux_sym_6449.lo] at h

theorem aux_sym_4286 (e : aux_sym_6449 Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem aux_lem_5885 (e : aux_sym_6449 Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : aux_sym_1797 → Box q}
    (hX : AuxNs2909 X) : AuxNs2909 (aux_sym_352 (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have aux_sym_8036 : e.up () ≠ e.lo () := fun h => aux_lem_28446 e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases aux_sym_4286 e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne aux_sym_8036]
  exact aux_sym_1069.aux_lem_17925 hX (Equiv.ofBijective _ hbij)

theorem aux_lem_8906 (e : aux_sym_6449 Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : AuxStruct286}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (st α)) (s : ℤ) (X : aux_sym_1797 → Box q) :
    (aux_sym_254 (e.aux_sym_4519 s) (e.aux_lem_9120 s) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X =
      (J (e.up ())).Y (fun o => e.aux_sym_4519 s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.aux_sym_4519 s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => aux_sym_6449.aux_eq_lem_869 e s (X o) (e.lo ()) (aux_lem_28446 e)
  show (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => e.aux_sym_4519 s (X o)) = _
  rw [aux_eq_lem_11703 e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem zmod_le_of_nnreal_lem (e : aux_sym_6449 Unit Empty σ) {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (st α)) {X : aux_sym_1797 → Box q} (hX : AuxNs2909 X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (aux_sym_352 E₁ E₂) ∧
      aux_sym_297 (fun o => E₁ o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => X o (e.up ())) o) ≤ sc.τ ∧
      aux_sym_297 (fun o => E₂ o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
  have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ aux_sym_2439]
    push_cast
    linarith only [h_step_43576, h_step_51406, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := zmod_le_lem_9 (aux_lem_5885 e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem aux_le_lem_6633 {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_8625 : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have h_step_31917 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log aux_sym_4786]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos aux_sym_4786, e2]
  apply Real.exp_le_exp.2
  linarith

theorem aux_decl_373 {T G t Λ : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans h_step_41943
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_9449 : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have h_step_25335 : 1 ≤ t * G := by nlinarith
  have h_step_48548 : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT h_step_41509
      _ = t * G * T := by ring
  have h_step_17829 : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left h_step_25335 aux_sym_4786
      _ = t * G * T := by ring
  have h_step_25317 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have h_step_13020 : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) h_step_41509
  have h_step_54673 : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have h_step_43864 : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul h_step_54673 h_step_17829 aux_sym_4786 (by positivity)
  have h_step_49026 : 0 < G * T ^ 2 := by positivity
  have h_step_20755 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have h_step_19614 : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_48548 h_step_54673 (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ h_step_49026]; linarith
  have h_step_6343 : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have h_step_14704 : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg h_step_20755
  have h_step_18414 : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_step_49026
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at h_step_14704 h_step_18414 ⊢
  generalize 1 / (G * T ^ 2) = I at hinv h_step_6343 ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at h_step_48548 h_step_17829 h_step_25317 h_step_54673 h_step_43864 hK1 hcx h_step_18414 hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h_step_38512 : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_28230 : x ≤ x ^ 4 := by simpa using h_step_38512 (a := 1) (b := 4) (by norm_num)
  have aux_sym_8200 : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) h_step_18414 h_step_14704 (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) h_step_14704
    linarith
  have h_step_24503 : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 h_step_24503 ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have h_step_15048 : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have aux_sym_7333 : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have h_step_388 : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul h_step_15048 h_step_25317 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at aux_sym_7333 h_step_388 ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ h_step_49026.le h_step_43864 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := h_step_38512 (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ aux_sym_7333 h_step_388 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := h_step_38512 (by norm_num)
      _ ≤ Λ := hΛ
  · have h_step_41833 : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ aux_sym_7333 h_step_388 10
        _ = x ^ 60 := by ring
    have h_step_256 : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := h_step_38512 (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := h_step_38512 (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) h_step_24673)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ aux_sym_4786 h_step_17829 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := h_step_38512 (by norm_num)
      _ ≤ Λ := hΛ

end aux_sym_10207.aux_sym_5838.AuxNs4733
