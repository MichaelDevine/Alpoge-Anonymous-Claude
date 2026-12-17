module
public import Proofs.Measure.MeasureZmodPrime128
public import Proofs.Measure.MeasureZmodPrimeLe34
public import Proofs.Measure.MeasureSubgroupZmod4
import Proofs.Measure.MeasureIntegralFilterLe5
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyLe7
public import Proofs.Measure.MeasureEventuallyFilterLe16
public import Proofs.Measure.MeasureZmodPrime23
public import Proofs.Measure.MeasureZmodPrimeEq27

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
section aux_sym_7357
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end aux_sym_7357
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_ne_zero_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.aux_decl_53 n C₀ (k + 1)) (s.aux_decl_53 n C₀ k), ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E (aux_sym_1850 B.Y) ∧
      Indep B.X (aux_sym_352 B.Y E) ∧ (∀ v, aux_decl_574 (B.g v) E = E) ∧ ∀ v ≤ s.aux_sym_3125 C₀ + 1,
      aux_sym_297 (fun ω => aux_sym_81 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ aux_sym_81 p.1 n (aux_sym_76 B.X (fun ω => v * aux_sym_1850 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_34 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_1480 hat wrap aux_sym_5952 p k hk B
  obtain ⟨hX, hY, hi⟩ := aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))
  obtain ⟨E₀, h_step_35869⟩ := hat (aux_sym_1480 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_step_38355, aux_sym_3303⟩ := zmod_eq_lem_112 B h_step_35869
  refine ⟨E, hE, h_step_38355, aux_sym_3303, fun v aux_sym_6589 => (zmod_le_lem_21 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.aux_sym_3125 C₀ + 1 : ℕ) * (s.aux_decl_53 n C₀ k : ℝ)) / s.aux_decl_53 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_14 (n C₀ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)), ∀ j < n, ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_22 2 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_log_le_lem_2 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 8 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_2300 log ⟨_, hi⟩ hl aux_sym_5952 p W _
    T j hj L L' hL hL' h
  have aux_sym_8482 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_4 (T.fld_474 j hj).eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) hL hL' h aux_sym_8482
  have aux_sym_4185 := aux_sym_2300 _ _ (by positivity) le_rfl (log p)
  have small : s.aux_sym_1530 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at aux_sym_3679
  refine aux_sym_3679.trans (le_trans ?_ (aux_sym_4185.trans small))
  gcongr
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_17 (n C₀ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, AuxNs2909 (aux_sym_352 E₁ E₂) →
    dist (AuxNs3026 T j E₁ E₂ c) ((AuxNs3026 T j E₁ E₂ c).aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_2 17 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (1600 * (n + 1)) (aux_sym_5167.aux_sym_2357.aux_le_lem_4963 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := aux_lem_31063 hE c
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hL
  have hG : aux_sym_2804 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.fld_2418 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : aux_sym_2804 (AuxNs3026 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (aux_sym_6881 _) (by linarith)
    linarith [aux_le_lem_3726 (T.q j (aux_decl_292 E₁ E₂ c)) (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E₂), aux_eq_lem_14871 (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) (T.G j E₂),
      T.fld_686 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.fld_1160 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by gcongr; linarith
    _ = s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_21 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0), AuxNs3858 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * aux_sym_2804 x ^ 2 ≤ a ^ 2 → aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 17 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_2 19 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 1 17 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_11,
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s clip aux_sym_1530 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have aux_sym_3679 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi aux_sym_3679 dist_nonneg (by linarith)).trans (by simpa using aux_sym_1530)
end aux_sym_4249.aux_sym_1256.AuxNs4126
