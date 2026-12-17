module
public import Proofs.Measure.MeasureZmodPrime90
public import Proofs.Measure.MeasureZmodPrime124
import Proofs.Measure.MeasureZmodPrimeLe70
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodPrimeLe15
public import Proofs.Measure.MeasurePrimeEventuallyLe5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs5947
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [W.IsDense]
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_26 (c : ℝ) (b : ℕ)
    (hT : c ≤ aux_sym_5167.aux_sym_2357.AuxNs34.T) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ x : ℝ,
    x ≤ c * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_54 c 1 (2 * b) hT,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b ^ 2 = (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_23 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 2 * a' + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J)
    (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (j : ℕ), j < n →
    ∀ B : Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j)), ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) ≤ 1) ∧
      (aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam →
        AuxStruct242 T j ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_65 h₀,
    aux_sym_5167.aux_sym_2357.eventually_lem_11 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_18 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_26 40 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 3 0 a' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (2 * (a' + 1) + 1 + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hp ok sz ⟨ht, aux_sym_3877, _⟩ root last one one' p W _ T j hj B
  clear h_step_10728
  have hl : 0 < s.lam := by linarith
  have aux_sym_4185 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, aux_sym_403, aux_sym_3679, main⟩ := aux_sym_5167.aux_sym_2357.dist_le_lem_325 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [aux_sym_4185] at aux_sym_3679 main
  refine ⟨z, aux_sym_403, fun E hE => (aux_sym_3679 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_18 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 4 * a' + 11 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J)
    (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) (j : ℕ), j < n →
    ∀ (B : Box (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) (s.aux_decl_53 n C₀ 1)) (δ : ℝ) (yh), aux_sym_7899 T j δ yh →
    ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) → dist z (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam →
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z))) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam →
        ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) → dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z)) (T.q j E) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_65 h₀,
    aux_sym_5167.aux_sym_2357.eventually_lem_11 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_18 n h₀,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_26 320 b (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_26 572 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 17 0 a' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (2 * b + 1 + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (2 * √(n + 1)) (aux_sym_5167.aux_sym_2357.aux_le_lem_8355 n)] with
    s hp ok sz ⟨ht, aux_sym_3877, _⟩ root aux_sym_8209 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear h_step_10728
  have hl : 0 < s.lam := by linarith
  have aux_sym_4185 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, aux_sym_403, aux_sym_3679, main⟩ := aux_sym_5167.aux_sym_2357.dist_le_lem_163 (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, aux_sym_4185] at aux_sym_3679 main
  refine ⟨z, aux_sym_403, fun E₁ E₂ h₁ h₂ => (aux_sym_3679 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (2 * b + 1 + 1) * s.lam with hx
  have aux_sym_797 : x ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have aux_sym_3429 : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have aux_sym_6810 : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
    have : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := aux_sym_8209 (22 * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam) * (4 * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) + 22 * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b * s.lam)) (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_step_37031 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_step_37031
  linarith
end aux_sym_4249.aux_sym_1256
