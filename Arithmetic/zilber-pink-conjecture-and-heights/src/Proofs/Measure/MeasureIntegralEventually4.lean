module
public import Proofs.Measure.MeasurableMeasureIntegral119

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

def integralNnrealDef (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem le_of_nnreal_lem_103 {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ integralNnrealDef l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem le_of_nnreal_lem_43 {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : AuxNs3714 l e) : integralNnrealDef l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, h_step_53569⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, h_step_53569⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold integralNnrealDef
  nlinarith [hle, hint]

def integralLogSqrtDef (c : ℕ) : Prop :=
  ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀] (e : ℝ → ℝ≥0),
    AuxNs6363 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → AuxNs3714 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    auxDef_7443 w ω S l e q₀ B err →
    auxDef_7443 w ω S l (nnreal_aux_2 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (nnreal_aux_2 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S)

def nnrealDef_186 (w : AuxNs1686) (ω : AuxNs26) (S G l : ℝ) : Prop :=
  ∀ (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), AuxNs3714 l e →
    AuxNs2627 ω S 1 (fun _ : Unit => q) → AuxNs2627 ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G → err ≤ 1 →
    auxDef_7443 w ω S l e q B err → auxDef_7443 w ω S l e q' (B + 2 * S ^ 45) (err + 2 / S)

structure AuxNs1802 (w : AuxNs1686) (ω : AuxNs26) (S G L l : ℝ) (b aux_sym_10316 K : ℕ) : Prop where
  reg : AuxNs6363 ω S G
  aux_sym_5953 : 3 ≤ K
  aux_sym_2597 : (K : ℝ) ≤ L ^ 2
  fld_1220 : 100 ≤ L
  aux_sym_2153 : Real.log S ≤ L
  log_fld_16 : ∀ P ∈ ω.S, Real.log P ≤ L
  fld_2427 : L ^ aux_sym_10316 ≤ S
  aux_sym_5359 : S ^ 60 ≤ l
  aux_sym_6553 : l ^ 2 ≤ G
  aux_sym_8911 : ∀ P ∈ ω.S, l ^ 2 ≤ P
  fld_1258 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * L
  step : integralLogSqrtDef aux_sym_10316
  shrink : nnrealDef_186 w ω S G l

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem aux_sym_3664 : 100 ≤ S := hs.reg.1

theorem aux_lt_lem_368 : 0 < l := lt_of_lt_of_le (by have := hs.aux_sym_3664; positivity) hs.aux_sym_5359

theorem aux_sym_8408 {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ} (he : AuxNs3714 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S) (h_step_1806 : err ≤ S ^ (-(1 / 2) : ℝ))
    (hq₀ : q₀ = Nat.sqrt q * b) (h : auxDef_7443 w ω S l e q₀ B err) :
    auxDef_7443 w ω S l (nnreal_aux_2 K e) q
      (B + Real.log (Nat.sqrt q) * (2 * integralNnrealDef l (nnreal_aux_2 K e) - integralNnrealDef l e) + l * L ^ aux_sym_10316)
      (err + 10 / S) :=
  hs.step w ω S G L l B err K b q q₀ e hs.reg (by linarith [hs.fld_1220]) hs.fld_2427 hs.aux_sym_2153 hs.log_fld_16 hs.aux_sym_5359
    hs.aux_sym_6553 he hs.aux_sym_8911 hs.aux_sym_5953 hs.aux_sym_2597 hs.fld_1258 hs.bL hbq hq hB h_step_1806 hq₀ h

end AuxNs1802

def AuxNs262 (w : AuxNs1686) (ω : AuxNs26) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (X E : ℝ) : Prop :=
  ∃ B err, auxDef_7443 w ω S l e q B err ∧ B ≤ integralNnrealDef l e * Real.log q + X ∧ err ≤ E

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem log_of_sqrt_nnreal_lem {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ} (he : AuxNs3714 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : integralNnrealDef l e * Real.log q₀ + X ≤ l * S)
    (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : AuxNs262 w ω S l e q₀ X E) :
    AuxNs262 w ω S l (nnreal_aux_2 K e) q (X + integralNnrealDef l e * Real.log b + l * L ^ aux_sym_10316) (E + 10 / S) := by
  obtain ⟨B, err, hH, h_step_50523, h_step_1806⟩ := h
  refine ⟨_, _, hs.aux_sym_8408 he hbq hq (h_step_50523.trans hB) (h_step_1806.trans hE) hq₀ hH, ?_, by linarith⟩
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have h_step_17208 : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have aux_sym_5417 : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast h_step_17208) (by exact_mod_cast aux_sym_989)
  have key := aux_le_lem_593 (B := B) (d := integralNnrealDef l e) (d' := integralNnrealDef l (nnreal_aux_2 K e))
    (h_step_13107 := Real.log (Nat.sqrt q)) (h_step_19073 := Real.log b) (h_step_27638 := Real.log q) (ex := X)
    (by rw [← aux_sym_5417]; exact h_step_50523) (log_sqrt_le_lem_44 q) (le_of_nnreal_lem_103 hs.aux_lt_lem_368.le _)
  linarith

theorem log_of_nnreal_lem {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ} (he : AuxNs3714 l e)
    (hq : AuxNs2627 ω S 1 (fun _ : Unit => q)) (hq' : AuxNs2627 ω S 1 (fun _ : Unit => q')) (h_step_55426 : (q' : ℝ) * S ^ 20 ≤ q)
    (hG : integralNnrealDef l e * Real.log q + X ≤ G) (hE : E ≤ 1) (h : AuxNs262 w ω S l e q X E) :
    AuxNs262 w ω S l e q' (X + integralNnrealDef l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, h_step_50523, h_step_1806⟩ := h
  refine ⟨_, _, hs.shrink e q q' B err he hq hq' h_step_55426 (h_step_50523.trans hG) (h_step_1806.trans hE) hH, ?_, by linarith⟩
  have : integralNnrealDef l e * Real.log q' + (X + integralNnrealDef l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      integralNnrealDef l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end AuxNs1802

namespace AuxNs1802
variable {w : AuxNs1686} {ω : AuxNs26} {S G L l : ℝ} {b aux_sym_10316 K : ℕ} (hs : AuxNs1802 w ω S G L l b aux_sym_10316 K)
include hs

theorem aux_le_lem_6207 : 1 ≤ S := by linarith [hs.aux_sym_3664]

theorem aux_le_lem_9244 : S ≤ l :=
  le_trans (le_self_pow₀ hs.aux_le_lem_6207 (by norm_num)) hs.aux_sym_5359

theorem aux_le_lem_1077 : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.aux_le_lem_6207 (by norm_num)) hs.aux_sym_5359

theorem aux_le_lem_3324 : l * S ≤ G := by
  have := hs.aux_le_lem_9244
  have := hs.aux_lt_lem_368
  nlinarith [hs.aux_sym_6553]

theorem aux_nonempty_lem : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.aux_sym_7409; rw [h] at this; simp at this
  · exact h

theorem aux_le_lem_6684 : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.aux_nonempty_lem
  have h1 := hs.fld_1258 P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.aux_le_lem_6207; positivity
  nlinarith

theorem aux_sym_8662 : 1 ≤ b := by
  have h := hs.aux_le_lem_6684
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.aux_le_lem_6207
  exact_mod_cast this.trans h

theorem log_le_lem_781 : 1 ≤ Real.log b := by
  have h := hs.aux_le_lem_6684
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.aux_sym_3664]) (le_self_pow₀ hs.aux_le_lem_6207 (by norm_num))
  have h_step_52102 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h_step_52102
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem of_log_lem_16 {n : ℕ} (hn : b ≤ n) (hln : Real.log n ≤ S) : AuxNs2627 ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.fld_1258 P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.aux_le_lem_6207 (by norm_num)
  have aux_sym_9715 : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.aux_le_lem_6207; positivity
  nlinarith

def U (_hs : AuxNs1802 w ω S G L l b aux_sym_10316 K) : ℝ := l * (360 * L + 2 + L ^ aux_sym_10316)

theorem log_le_of_nnreal_lem_5 {e : ℝ → ℝ≥0} (he : AuxNs3714 l e) :
    integralNnrealDef l e * Real.log b + l * L ^ aux_sym_10316 ≤ hs.U := by
  have hm := le_of_nnreal_lem_43 hs.aux_lt_lem_368 he
  have hm0 := le_of_nnreal_lem_103 hs.aux_lt_lem_368.le e
  have hlb := hs.bL
  have h_step_22289 : 0 ≤ Real.log b := le_trans zero_le_one hs.log_le_lem_781
  have hl := hs.aux_lt_lem_368
  have hL := hs.fld_1220
  unfold U
  nlinarith [mul_le_mul hm hlb h_step_22289 (by linarith)]

theorem le_of_log_nnreal_lem_4 {e : ℝ → ℝ≥0} (he : AuxNs3714 l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    integralNnrealDef l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := le_of_nnreal_lem_43 hs.aux_lt_lem_368 he
  have hm0 := le_of_nnreal_lem_103 hs.aux_lt_lem_368.le e
  have hlb := hs.bL
  have hl := hs.aux_lt_lem_368
  have hL := hs.fld_1220
  have h_step_13364 := hs.aux_le_lem_1077
  have hLc : 0 ≤ L ^ aux_sym_10316 := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end AuxNs1802

end AuxNs423
end aux_sym_9833
