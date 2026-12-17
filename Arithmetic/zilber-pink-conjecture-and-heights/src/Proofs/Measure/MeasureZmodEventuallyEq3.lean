module
public import Proofs.Measure.MeasurePrimeEventuallyLe5
import Proofs.Measure.MeasureZmodPrimeEq61
import Proofs.Measure.MeasureZmodPrimeEq54
import Proofs.Measure.MeasureZmodPrimeEq26
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodPrimeLe12
public import Proofs.Measure.MeasureZmodPrimeLe16
public import Proofs.Measure.MeasureZmodPrimeLe7
public import Proofs.Measure.MeasureZmodEventuallyEq7

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs1721
private theorem aux_eq_lem_486 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem aux_lem_17856 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem aux_lem_7908 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem aux_le_lem_6405 (s : Sc) (n C₀ k : ℕ) : s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem aux_eq_lem_13530 {s : Sc} {n C₀ p : ℕ} (h : aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (aux_sym_5167.aux_sym_2357.aux_sym_7793 s) (2 * a)) = (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam := by
  have ht : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith [h.fld_360]
  have := h.aux_sym_9855
  rw [(h.aux_le_lem_9556 _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; positivity), aux_sym_5167.aux_sym_2357.aux_sym_5656, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_lt_lem
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → W.M.F), AuxStruct242 T j δ yo →
    AuxStruct325 T s j δ (s.aux_decl_53 n C₀ (ex n j)) yo → AuxNs2375 T j (10 * δ + 1) (2 * s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_21 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀)] with s num aux_sym_1480 p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.zmod_log_le_lem_5 (aux_lem_7908 n j)
  have aux_sym_531 := fun (Y : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j))) hY =>
    (aux_sym_1480 _ Y (by rw [aux_lem_17856 n j]; exact aux_le_lem_6405 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, aux_sym_1326, -⟩ := aux_lem_9289 (ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_step_8013, h_step_47024⟩ := aux_lem_9289 (ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) aux_sym_1326.1
    exact dist_nonneg.trans (hS.up E' E (aux_lem_10183 h_step_8013 aux_sym_1326 h_step_47024))
  refine ⟨fun X V hX hi hV => (aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_15 h hj hq hS hP aux_sym_531 ?_ hX hi hV).trans (by linarith),
    fun X E hu => (aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_21 h hj hq hS hP aux_sym_531 ?_ hu).trans (by linarith)⟩
  · exact h.aux_le_lem_62 (by exact_mod_cast NeZero.pos _) (by rw [aux_eq_lem_486 hj]; exact h.ratio _)
  · rw [aux_lem_17856 n j]
    exact_mod_cast h.aux_le_lem_7587 _
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_lem_2 (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 6 * a' + 9 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (j : ℕ), j < n → ∀ (yo : (aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) → W.M.F)
    (X : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n j + 1))) (X' : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n (j + 1) + 1))),
    AuxStruct242 T j ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam) yo → AuxNs2375 T j ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam) (2 * s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) yo →
    AuxNs2909 (aux_sym_352 X X') →
    let v := aux_decl_921 X' ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X')))
    aux_sym_2804 (aux_sym_10645 v) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam →
    ∃ yh, aux_sym_7899 T j ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) yh ∧ ∀ E, aux_sym_7357 s E (aux_sym_1850 X') → dist v (yh E) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_21 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (r + (2 * r + 1) + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 10 r (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 30 (2 * r + 1) r (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 5 0 a' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s num aux_sym_1480 one ⟨pos, anti, _⟩ lin aux_sym_1413 last p W _ T j hj yo X X' hS hP hu v aux_sym_6589
  clear h_step_10728
  have h := num p
  have hl := h.aux_sym_9855
  have ht : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith [h.fld_360]
  obtain ⟨E₀, h_step_26637, h_step_15578⟩ := (aux_sym_1480 _ X' (aux_le_lem_6405 s n C₀ _) (aux_sym_3104.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.aux_le_lem_9556 r
  have e₁ : 10 * ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * (5 * ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (2 * r + 1) * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, aux_sym_5167.aux_sym_2357.aux_sym_5656, aux_sym_5167.aux_sym_2357.aux_sym_5656]; ring
  obtain ⟨yh, hM, hd⟩ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_log_lem_18 h hj (h.zmod_log_le_lem_5 (aux_lem_7908 n j)) (h.aux_le_lem_7587 _) (h.aux_le_lem_748 _) ρ₁ one e₁ e₂
    (aux_eq_lem_13530 h (a' + 1)).le hS hP hu h_step_26637 h_step_15578 aux_sym_6589
  have fin : 5 * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 1) * s.lam) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_6 (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 2 * a' + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (j : ℕ), j < n → ∀ (X' : aux_sym_1797 → ZMod (s.aux_decl_53 n C₀ (ex n (j + 1) + 1))) (V : aux_sym_1797 → ℤ),
    AuxNs2909 X' → Indep X' V → AuxNs2627 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n C₀ (ex n (j + 1))) →
    ∃ E₀, aux_sym_7357 s E₀ (aux_sym_1850 X') ∧ ∀ E, aux_sym_7357 s E V →
      dist (aux_decl_921 V ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • T.q j E₀ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X' V))) (s.aux_sym_9989 • T.G (j + 1) E) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_21 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (by omega : 1 ≤ C₀),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 4 0 a' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 (2 * (a' + 1)) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s num aux_sym_1480 one last hρ p W _ T j hj X' V hX hi hV hm
  clear h_step_10728
  have h := num p
  obtain ⟨X₀, h_step_46395, h_step_67⟩ := (aux_sym_1480 _ X' (aux_le_lem_6405 s n C₀ _) hX).2 p
  obtain ⟨L₀, h_step_52476, h_step_4487⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.aux_le_lem_9556 (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.aux_decl_53 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.aux_le_lem_748 (ex n (j + 1)), h.aux_le_lem_10697] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.aux_decl_53 n C₀ (ex n (j + 1) + 1))
  have aux_sym_1714 : (s.aux_decl_53 n C₀ (ex n (j + 1)) : ℝ) / s.aux_decl_53 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.aux_le_lem_62 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.aux_sym_1946]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.aux_decl_53 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, h_step_35869, hd⟩ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_log_lem_11 h (T := T) hj (h.log_fld_35 _ (aux_lem_7908 n (j + 1))) (h.aux_le_lem_7587 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm aux_sym_1714 h_step_46395 h_step_67 h_step_52476 h_step_4487
  refine ⟨E₀, h_step_35869, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.aux_sym_9855.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [aux_eq_lem_13530 h]
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_9 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (x x' : (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : aux_sym_1797 → ℤ) (Q : ℤ) (E' : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)),
    AuxStruct273 x → AuxStruct273 x' → Le x (aux_sym_9505 W) → Le x' (aux_sym_9505 W) → Loc X → Loc Y → AuxNs2627 s n C₀ (fun ω => X ω + Q * Y ω) →
    AuxNs2909 E' → Indep E' (fun ω => X ω + Q * Y ω) → aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_21 n h₀,
    aux_sym_5167.aux_sym_2357.aux_lem_10138 (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 8 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ aux_sym_1480 h_step_8013 hi h_step_37805
  clear h_step_16647
  obtain ⟨L₀, h_step_52476, h_step_4487⟩ := aux_sym_1480.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_16 (num p) hx hx' le h_step_52476 h_step_4487 h_step_8013 hi h_step_37805
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (aux_le_lem_2907 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end aux_sym_4249.aux_sym_1256
