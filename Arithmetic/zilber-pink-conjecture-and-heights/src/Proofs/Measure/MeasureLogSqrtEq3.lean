module
public import Proofs.Measure.MeasureIntegralEventually4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs423
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem AuxNs262.mono {w : AuxNs1686} {ω : AuxNs26} {S l : ℝ} {e : ℝ → ℝ≥0} {q : ℕ} [NeZero q] {X X' E E' : ℝ}
    (h : AuxNs262 w ω S l e q X E) (hX : X ≤ X') (hE : E ≤ E') : AuxNs262 w ω S l e q X' E' := by
  obtain ⟨B, err, hH, hB, h_step_1806⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

theorem sqrt_eq_lem_4 (b : ℕ) : Nat.sqrt (b ^ 6) * b = b ^ 4 := by
  have : b ^ 6 = b ^ 3 * b ^ 3 := by ring
  rw [this, Nat.sqrt_eq]; ring

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem log_le_lem_530 : 0 ≤ Real.log b := le_trans zero_le_one hs.log_le_lem_781

theorem aux_le_lem_10061 : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.aux_le_lem_6684
  have h1 := hs.aux_le_lem_6207
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have h_step_34045 : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) h_step_34045

theorem aux_decl_60 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : AuxNs3714 l e₀) {X₀ E₀ h_step_13129 h_step_43883 : ℝ} {R : ℕ}
    (h_step_7659 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (aux_sym_2784 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_step_42629 : 2 * l * S ^ (1 / 4 : ℝ) + h_step_13129 ≤ l * S) (h_step_8288 : h_step_43883 ≤ S ^ (-(1 / 2) : ℝ))
    (aux_sym_4735 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ h_step_13129) (hE : E₀ + R * (12 / S) ≤ h_step_43883)
    (h0 : AuxNs262 w ω S l e₀ (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, AuxNs262 w ω S l ((nnreal_aux_2 K)^[r] e₀) (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have h_step_23455 : 0 ≤ hs.U := by
    unfold U; have := hs.aux_lt_lem_368; have := hs.fld_1220; positivity
  have hb1 := hs.aux_sym_8662
  have h_step_47627 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_step_8541 : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.log_le_lem_530
  have h_step_4966 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.of_log_lem_16 (Nat.le_self_pow (by norm_num) b) (by rw [h_step_47627]; linarith)
  have h_step_3660 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.of_log_lem_16 (Nat.le_self_pow (by norm_num) b) (by rw [h_step_8541]; linarith)
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have h_step_11902 := ih (by omega)
    have h_step_45126 := he₀.iterate K r
    have hm := le_of_nnreal_lem_43 hs.aux_lt_lem_368 h_step_45126
    have hm0 := le_of_nnreal_lem_103 hs.aux_lt_lem_368.le ((nnreal_aux_2 K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have h_step_55049 : X₀ + 2 * r * hs.U + 2 * hs.U ≤ h_step_13129 := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.aux_le_lem_6207; positivity
    have h_step_52888 : E₀ + r * (12 / S) + 12 / S ≤ h_step_43883 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.aux_le_lem_6207; positivity
    have h_step_44273 : 2 / S + 10 / S = 12 / S := by ring
    have h_step_42554 : (0 : ℝ) ≤ 10 / S := by have := hs.aux_le_lem_6207; positivity
    have h_step_23570 : integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_step_7659 (by positivity) (by linarith [hs.aux_lt_lem_368])]
    have h1 := hs.log_of_nnreal_lem h_step_45126 h_step_4966 h_step_3660 hs.aux_le_lem_10061
      (by rw [h_step_47627]; nlinarith [hs.aux_le_lem_3324]) (by linarith) h_step_11902
    have aux_sym_4104 : integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.le_of_log_nnreal_lem_4 h_step_45126 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          integralNnrealDef l ((nnreal_aux_2 K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.log_of_sqrt_nnreal_lem (q := b ^ 6) (q₀ := b ^ 4) h_step_45126 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [h_step_47627]; exact h_step_7659)
      (by rw [h_step_47627, h_step_8541]; exact aux_sym_4104)
      (by linarith) (sqrt_eq_lem_4 b).symm h1
    rw [← Function.iterate_succ_apply' (nnreal_aux_2 K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [h_step_47627, h_step_8541]
      have c1 := hs.le_of_log_nnreal_lem_4 h_step_45126 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.log_le_of_nnreal_lem_5 h_step_45126
      push_cast
      linarith
    · push_cast; nlinarith

end AuxNs1802

instance h_step_55371 {b q : ℕ} [NeZero b] [NeZero q] (j : ℕ) : NeZero (sqrtDef_7 b q j) :=
  ⟨(Nat.one_le_iff_ne_zero.mp (aux_le_lem_1630 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) j))⟩

theorem aux_le_lem_6378 {b q i : ℕ} (hb : 1 ≤ b) (h_step_41736 : ∀ j < i, b ^ 4 ≤ sqrtDef_7 b q j) :
    ∀ j ≤ i, sqrtDef_7 b q j ≤ q := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hj' := h_step_41736 j (by omega)
    have h_step_22851 := ih (by omega)
    rw [sqrt_eq_lem_5]
    have h_step_51704 : b * b ≤ sqrtDef_7 b q j := le_trans (by nlinarith [Nat.one_le_pow 2 b hb]) hj'
    have h1 : b ≤ Nat.sqrt (sqrtDef_7 b q j) := Nat.le_sqrt.mpr h_step_51704
    calc Nat.sqrt (sqrtDef_7 b q j) * b ≤ Nat.sqrt (sqrtDef_7 b q j) * Nat.sqrt (sqrtDef_7 b q j) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ sqrtDef_7 b q j := Nat.sqrt_le _
      _ ≤ q := h_step_22851

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem aux_sym_9406 [NeZero b] {q : ℕ} [NeZero q] {i : ℕ} (h_step_41736 : ∀ j < i, b ^ 4 ≤ sqrtDef_7 b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (aux_sym_7719 : AuxNs3714 l e') {X₁ E₁ h_step_13129 h_step_43883 : ℝ}
    (h_step_42629 : 2 * l * S ^ (1 / 4 : ℝ) + h_step_13129 ≤ l * S) (h_step_8288 : h_step_43883 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ h_step_13129) (hE : E₁ + i * (10 / S) ≤ h_step_43883)
    (h0 : AuxNs262 w ω S l e' (sqrtDef_7 b q i) X₁ E₁) :
    ∀ t ≤ i, AuxNs262 w ω S l ((nnreal_aux_2 K)^[t] e') (sqrtDef_7 b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have h_step_23455 : 0 ≤ hs.U := by
    unfold U; have := hs.aux_lt_lem_368; have := hs.fld_1220; positivity
  have h_step_42554 : (0 : ℝ) ≤ 10 / S := by have := hs.aux_le_lem_6207; positivity
  have hb1 := hs.aux_sym_8662
  have aux_sym_1386 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := aux_le_lem_6378 hb1 h_step_41736
  have h_step_39531 : ∀ j ≤ i, Real.log (sqrtDef_7 b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ sqrtDef_7 b q j := by exact_mod_cast aux_le_lem_1630 hb1 aux_sym_1386 j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have h_step_11902 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at h_step_11902
    rw [hji]
    have h_step_45126 := aux_sym_7719.iterate K t
    have hm := le_of_nnreal_lem_43 hs.aux_lt_lem_368 h_step_45126
    have hm0 := le_of_nnreal_lem_103 hs.aux_lt_lem_368.le ((nnreal_aux_2 K)^[t] e')
    have h_step_41314 : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have h_step_10031 : X₁ + t * hs.U + hs.U ≤ h_step_13129 := by nlinarith
    have h_step_31211 : E₁ + t * (10 / S) + 10 / S ≤ h_step_43883 := by nlinarith
    have h_step_48928 := h_step_39531 (j + 1) (by omega)
    have h_step_53710 : 0 ≤ Real.log (sqrtDef_7 b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast aux_le_lem_1630 hb1 aux_sym_1386 (j + 1))
    have h_step_23570 : integralNnrealDef l ((nnreal_aux_2 K)^[t] e') * Real.log (sqrtDef_7 b q (j + 1)) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_step_48928 h_step_53710 (by linarith [hs.aux_lt_lem_368])]
    have h2 := hs.log_of_sqrt_nnreal_lem (q := sqrtDef_7 b q j) (q₀ := sqrtDef_7 b q (j + 1)) h_step_45126 (h_step_41736 j (by omega))
      (h_step_39531 j (by omega)) (by linarith) (by linarith) (sqrt_eq_lem_5 b q j) h_step_11902
    rw [← Function.iterate_succ_apply' (nnreal_aux_2 K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.log_le_of_nnreal_lem_5 h_step_45126
      push_cast
      linarith
    · push_cast; linarith

end AuxNs1802

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem aux_sym_338 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : AuxNs3714 l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : AuxNs262 w ω S l e₀ (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (h_step_7659 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (aux_sym_2784 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_step_42629 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (h_step_8288 : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (aux_sym_4735 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    AuxNs262 w ω S l ((nnreal_aux_2 K)^[N] e₀) q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have h_step_23455 : 0 ≤ hs.U := by
    unfold U; have := hs.aux_lt_lem_368; have := hs.fld_1220; positivity
  have hS1 := hs.aux_le_lem_6207
  have hS0 : 0 < S := by linarith
  have hb1 := hs.aux_sym_8662
  have aux_sym_1386 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.log_le_lem_530
  obtain ⟨i, aux_sym_11024, aux_sym_4595, h_step_34892⟩ := le_of_log_lem_66 hb1 aux_sym_1386 hN
  set R := N - i with hR
  have h_step_14946 : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have h_step_12408 : (0 : ℝ) ≤ R := by positivity
  have aux_sym_8999 : (0 : ℝ) ≤ i := by positivity
  have h_step_47806 := hs.aux_decl_60 he₀ (R := R) h_step_7659 aux_sym_2784 h_step_42629 h_step_8288 aux_sym_4735 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := aux_le_lem_6378 hb1 h_step_34892
  have h_step_44443 : (1 : ℝ) ≤ sqrtDef_7 b q i := by exact_mod_cast aux_le_lem_1630 hb1 aux_sym_1386 i
  have h_step_14667 : Real.log (sqrtDef_7 b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have h_step_6359 : b ≤ sqrtDef_7 b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [aux_eq_lem_12180] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := aux_le_lem_2408 (h_step_34892 j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have h_step_47627 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_step_4966 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.of_log_lem_16 (Nat.le_self_pow (by norm_num) b) (by rw [h_step_47627]; linarith)
  have h_step_41226 : AuxNs2627 ω S 1 (fun _ : Unit => sqrtDef_7 b q i) := hs.of_log_lem_16 h_step_6359 (by linarith)
  have h_step_55426 : (sqrtDef_7 b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (sqrtDef_7 b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast aux_sym_4595.le
    have := hs.aux_le_lem_10061
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have h_step_51263 := he₀.iterate K R
  have hm := le_of_nnreal_lem_43 hs.aux_lt_lem_368 h_step_51263
  have hm0 := le_of_nnreal_lem_103 hs.aux_lt_lem_368.le ((nnreal_aux_2 K)^[R] e₀)
  have h_step_23570 : integralNnrealDef l ((nnreal_aux_2 K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm h_step_7659 (by positivity) (by linarith [hs.aux_lt_lem_368])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have h_step_55921 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have h_step_56043 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have h_step_3163 : (0 : ℝ) ≤ 2 / S := by positivity
  have h_step_45126 := hs.log_of_nnreal_lem h_step_51263 h_step_4966 h_step_41226 h_step_55426 (by rw [h_step_47627]; nlinarith [hs.aux_le_lem_3324])
    (by linarith) h_step_47806
  have h_step_43911 : 0 ≤ Real.log (sqrtDef_7 b q i) := Real.log_nonneg h_step_44443
  have h_step_37436 : Real.log (sqrtDef_7 b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have aux_sym_464 : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast aux_sym_4595.le) aux_sym_464)
  have h_step_7159 := hs.le_of_log_nnreal_lem_4 h_step_51263 (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (sqrtDef_7 b q i))
    (by linarith) (by rw [h_step_47627] at h_step_37436 ⊢; linarith)
  have h_step_46906 := h_step_45126.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have aux_sym_446 := hs.aux_sym_9406 h_step_34892 hq h_step_51263 (h_step_13129 := X₀ + (2 * N + 1) * hs.U) (h_step_43883 := E₀ + (12 * N + 2) / S) h_step_42629 h_step_8288
    (by linarith) (by linarith) h_step_46906 i le_rfl
  rw [Nat.sub_self] at aux_sym_446
  have h_step_8237 : AuxNs262 w ω S l ((nnreal_aux_2 K)^[i] ((nnreal_aux_2 K)^[R] e₀)) q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := aux_sym_446
  rw [← Function.iterate_add_apply] at h_step_8237
  have h_step_51390 : i + R = N := by omega
  rw [h_step_51390] at h_step_8237
  exact h_step_8237.mono (by linarith) (by linarith)

end AuxNs1802

end AuxNs423
end aux_sym_9833
