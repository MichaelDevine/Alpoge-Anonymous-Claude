module
public import Proofs.Measure.MeasurePrimeEventually5
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureIntegrableIntegral64
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasurableMeasureIntegralIff3

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
section Exact
variable {L : Type*} [aux_sym_7861 L]
private theorem aux_iff_lem_677 {z : aux_sym_6440 L} {R : ℝ} : aux_sym_740 z R ↔ z.AuxNs381 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem aux_le_lem_4091 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem aux_le_lem_8110 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_2 (c : ℕ)
    (h_step_16647 : 4 * c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0), AuxNs3858 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) * aux_sym_2804 x ≤ a → dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_5,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (4 * c) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s h_step_53267 ⟨ht, hl, aux_sym_5952⟩ h_step_21458 ⟨_, _, aux_sym_1530, _⟩ L _ x a hx ha hσ
  clear h_step_16647
  have h_step_17229 : 0 < s.lam := by linarith
  have h_step_35628 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by positivity
    have zero : x = 0 := aux_iff_lem_479.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (aux_sym_6881 x))
    have range : aux_sym_740 x (0 : ℝ≥0) := zero ▸ ⟨aux_sym_6440.aux_eq_lem_12571 (by simp), fun _ => aux_sym_6440.aux_eq_lem_3421⟩
    rw [range.aux_eq_lem_10710, dist_self]
    exact (aux_sym_1530 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (aux_sym_1530 c).le two_ne_zero).1 ?_
  calc dist x (x.aux_decl_133 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌉₊ * aux_sym_2804 x ^ 2 / a ^ 2) ^ ⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌉₊ :=
        hx.dist_of_nnreal_lem_2 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
        gcongr
        exact aux_le_lem_8110 ht pos (aux_sym_6881 x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ h_step_35628 ((Real.log_le_iff_le_exp h_step_35628).1 h_step_53267)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_step_21458
    _ = s.aux_sym_1530 c ^ 2 := by rw [Sc.aux_sym_1530, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : AuxStruct53 K}
end Model
end aux_sym_4249.aux_sym_1256
