module

public import Proofs.Measure.MeasurePrimeEventuallyLe5
import Proofs.Measure.MeasureZmodPrimeEq61
import Proofs.Measure.MeasureZmodPrimeEq54
import Proofs.Measure.MeasureZmodPrimeEq26

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs1721

private theorem aux_eq_lem_486 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem aux_lem_17856 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem aux_lem_7908 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem aux_le_lem_6405 (s : Sc) (n C₀ k : ℕ) : s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem aux_eq_lem_13530 {s : Sc} {n C₀ p : ℕ} (h : aux_sym_25 s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.aux_sym_7793 (2 * a)) = s.aux_sym_5656 a * s.lam := by
  have ht : 0 < s.t := by linarith [h.fld_360]
  rw [(h.aux_le_lem_9556 _).2, Sc.aux_sym_5656, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.aux_sym_9855).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem zmod_eventually_lt_lem : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → W.M.F), AuxStruct242 T j δ yo →
    AuxStruct325 T s j δ (s.aux_decl_53 n C₀ (ex n j)) yo →
    AuxNs2375 T j (10 * δ + 1) (2 * s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [eventually_lem_21 n h₀, zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀)]
    with s hN h_step_34073 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.zmod_log_le_lem_5 (aux_lem_7908 n j)
  have aux_sym_1480 : ∀ Y : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j)), AuxNs2909 Y → ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n),
      AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (h_step_34073 _ Y (by rw [aux_lem_17856 n j]; exact aux_le_lem_6405 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, aux_sym_1326, -⟩ := aux_lem_9289 (ZMod (s.aux_decl_53 n C₀ (ex n j + 1)))
      (Z := fun _ : aux_sym_1797 => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_step_8013, h_step_47024⟩ := aux_lem_9289 (ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) aux_sym_1326.1
    exact dist_nonneg.trans (hS.up E' E (aux_lem_10183 h_step_8013 aux_sym_1326 h_step_47024))
  have hm : (2 * s.aux_decl_53 n C₀ (ex n (j + 1) + 1) : ℝ) / s.aux_decl_53 n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.aux_le_lem_62 (Nat.cast_pos.2 (by have := s.aux_le_lem_3922 n C₀ (ex n j); omega))
      (by rw [aux_eq_lem_486 hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (dist_le_of_zmod_lem_15 h hj hq hS hP aux_sym_1480 hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (dist_le_of_zmod_lem_21 h hj hq hS hP aux_sym_1480 (by rw [aux_lem_17856 n j]; exact h.aux_le_lem_7587 _) hu).trans
    (by linarith)

theorem zmod_eventually_lem_2 (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1)
    [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → W.M.F)
    (X : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) (X' : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n (j + 1) + 1))),
    AuxStruct242 T j (s.aux_sym_5656 a * s.lam) yo →
    AuxNs2375 T j (s.aux_sym_5656 a * s.lam) (2 * s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) yo →
    AuxNs2909 (aux_sym_352 X X') →
    let v := aux_decl_921 X' (s.aux_sym_7793 r • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X')))
    aux_sym_2804 (aux_sym_10645 v) ≤ s.aux_sym_5656 a * s.lam →
    ∃ yh, aux_sym_7899 T j (s.aux_sym_5656 a' * s.lam) yh ∧
      ∀ E, aux_sym_7357 s E (aux_sym_1850 X') → dist v (yh E) ≤ s.aux_sym_5656 a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [eventually_lem_21 n h₀, zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀), eventually_le_lem_54 10 r (a' + 1),
    eventually_le_lem_54 30 (2 * r + 1) r, eventually_le_lem_54 5 0 a', eventually_lt_lem_7, eventually_le_lem_59 (r + (2 * r + 1) + 1)]
    with s hN h_step_34073 aux_sym_10327 h_step_13922 aux_sym_6595 anti h1 p W _ T j hj yo X X' hS hP hu v aux_sym_6589
  have h := hN p
  have ht : 0 < s.t := by linarith [h.fld_360]
  have hl : 0 < s.lam := h.aux_sym_9855
  have hρ := (h.aux_le_lem_9556 r).2
  have aux_sym_10896 : s.aux_sym_5656 (r + (2 * r + 1) + 1) ≤ s.aux_sym_5656 (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.aux_sym_7793 r : ℝ) * (s.aux_sym_5656 (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.aux_sym_5656 (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_10896 (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right aux_sym_10327 hl.le]
  have e₂ : √(2 * (3 * (s.aux_sym_7793 r : ℝ) * s.lam * s.t) *
      (5 * ((s.aux_sym_7793 r : ℝ) * (s.aux_sym_5656 (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.aux_sym_5656 (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.aux_sym_5656 (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.aux_sym_5656 r * s.lam ^ 2 := mul_le_mul_of_nonneg_right h_step_13922 (sq_nonneg _)
      _ = _ := by rw [hr, Sc.aux_sym_5656, Sc.aux_sym_5656]; ring
  have e₃ : √(s.lam ^ 2 / s.aux_sym_7793 r) ≤ s.aux_sym_5656 (a' + 1) * s.lam := (hr ▸ aux_eq_lem_13530 h _).le
  have fin : 5 * (s.aux_sym_5656 (a' + 1) * s.lam) ≤ s.aux_sym_5656 a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at aux_sym_6595; nlinarith
  obtain ⟨h_step_15480, h_step_31261, -⟩ := aux_sym_3104.1 hu
  obtain ⟨E₀, h_step_26637, h_step_15578⟩ := (h_step_34073 _ X' (aux_le_lem_6405 s n C₀ _) h_step_31261).2 p
  obtain ⟨yh, hm, hd⟩ := aux_sym_162 h hj (h.zmod_log_le_lem_5 (aux_lem_7908 n j)) (h.aux_le_lem_7587 _) (h.aux_le_lem_748 _)
    (h.aux_le_lem_9556 r).1 h1 e₁ e₂ e₃ hS hP hu h_step_26637 h_step_15578 aux_sym_6589
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem zmod_eventually_le_lem_6 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1)
    [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ (X' : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n (j + 1) + 1))) (V : aux_sym_1797 → ℤ),
    AuxNs2909 X' → Indep X' V → AuxNs2627 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n C₀ (ex n (j + 1))) →
    ∃ E₀, aux_sym_7357 s E₀ (aux_sym_1850 X') ∧ ∀ E, aux_sym_7357 s E V →
      dist (aux_decl_921 V (s.aux_sym_7793 r • T.q j E₀ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X' V))) (s.aux_sym_9989 • T.G (j + 1) E) ≤
        s.aux_sym_5656 a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [eventually_lem_21 n h₀, zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀), aux_lem_28924 1 (2 * (a' + 1)),
    eventually_le_lem_59 (a' + 1), eventually_le_lem_54 4 0 a'] with s hN h_step_34073 hl h1 aux_sym_755 p W _ T j hj X' V h_step_31261 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.aux_decl_53 n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.aux_le_lem_748 (ex n (j + 1)), h.aux_le_lem_10697,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have aux_sym_1714 : (s.aux_decl_53 n C₀ (ex n (j + 1)) : ℝ) / s.aux_decl_53 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.aux_le_lem_62 (Nat.cast_pos.2 (by have := s.aux_le_lem_3922 n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.aux_sym_1946] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.aux_decl_53 n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, h_step_46395, h_step_67⟩ := (h_step_34073 _ X' (aux_le_lem_6405 s n C₀ _) h_step_31261).2 p
  obtain ⟨L₀, h_step_52476, h_step_4487⟩ := hV.2 p
  obtain ⟨E₀, h_step_35869, hd⟩ := aux_sym_9019 h (T := T) hj (h.log_fld_35 _ (aux_lem_7908 n (j + 1))) (h.aux_le_lem_7587 _)
    (by exact_mod_cast hP) (h.aux_le_lem_9556 _).1 (by rw [(h.aux_le_lem_9556 _).2]; linarith) h_step_31261 hi hm
    aux_sym_1714 h_step_46395 h_step_67 h_step_52476 h_step_4487
  refine ⟨E₀, h_step_35869, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at aux_sym_755
  rw [aux_eq_lem_13530 h]
  nlinarith [h.aux_sym_9855]

theorem zmod_eventually_le_lem_9 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (x x' : (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : aux_sym_1797 → ℤ) (Q : ℤ)
    (E' : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)),
    AuxStruct273 x → AuxStruct273 x' → Le x (aux_sym_9505 W) → Le x' (aux_sym_9505 W) → Loc X → Loc Y →
    AuxNs2627 s n C₀ (fun ω => X ω + Q * Y ω) →
    AuxNs2909 E' → Indep E' (fun ω => X ω + Q * Y ω) → aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_lem_21 n h₀, aux_lem_10138 (c + 1), eventually_le_lem_50 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ h_step_34073 h_step_8013 hi h_step_37805
  have h := hN p
  obtain ⟨L₀, h_step_52476, h_step_4487⟩ := h_step_34073.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := aux_sym_3228 h hx hx' le h_step_52476 h_step_4487 h_step_8013 hi h_step_37805
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (aux_le_lem_2907 s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.fld_360, h.aux_sym_6560] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end aux_sym_4249.aux_sym_1256
