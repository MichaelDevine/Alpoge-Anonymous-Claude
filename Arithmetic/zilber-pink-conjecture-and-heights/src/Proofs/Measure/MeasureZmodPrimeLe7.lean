module
public import Proofs.Measure.MeasureZmodPrimeLe72
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodPrime31
public import Proofs.Measure.MeasureZmodPrimeEq26

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p)
  {T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.aux_sym_5167.aux_sym_2357.le_of_zmod_lem {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : aux_sym_2804 (s.aux_sym_9989 • aux_sym_9505 W E) ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
  rw [aux_eq_lem_14871, h.aux_eq_lem_372]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.fld_360])).2 h.aux_sym_9855.le
  rw [aux_eq_lem_12804 hE.1, hE.H, ZMod.card]
  exact h.log_fld_18
include hj
omit [W.IsDense] in
theorem _root_.aux_sym_5167.aux_sym_2357.aux_le_lem_2839 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : aux_sym_2804 (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E) ≤ 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
  rw [aux_eq_lem_14871]
  refine mul_le_mul h.aux_le_lem_9615.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.fld_360])).2 (aux_sym_6881 _)
    (by linarith [h.aux_sym_9855])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.fld_2418 j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.aux_sym_5122, h.aux_sym_9024, h.fld_360]
omit [W.IsDense] in
theorem _root_.aux_sym_5167.aux_sym_2357.aux_le_lem_5166 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : aux_sym_2804 (T.q j E) ≤ 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
  refine (T.fld_686 j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.aux_sym_9855]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.fld_360], by nlinarith [h.aux_sym_9024, h.fld_360]⟩
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_log_lem_18 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_step_8840 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (aux_sym_1797 → ZMod q) → W.M.F} {X : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'}
    (hS : AuxStruct242 T j δ yo) (hP : AuxNs2375 T j δ (2 * q') yo) (hu : AuxNs2909 (aux_sym_352 X X')) {E₀ : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_26637 : AuxNs2909 E₀) (h_step_15578 : aux_sym_297 (fun ω => E₀ ω ≠ aux_sym_4713 _ (aux_sym_1850 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (aux_sym_6589 : aux_sym_2804 (aux_sym_10645 (aux_decl_921 X' (ρ • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X'))))) ≤ δ) :
    ∃ yh, aux_sym_7899 T j (5 * ε) yh ∧
      ∀ E, aux_sym_7357 s E (aux_sym_1850 X') → dist (aux_decl_921 X' (ρ • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨h_step_15480, -, iX⟩ := aux_sym_3104.1 hu
  obtain ⟨aux_sym_4813, aux_sym_9858⟩ := h.aux_sym_182 4
  obtain ⟨h_step_7304, aux_sym_7098⟩ := h.aux_sym_182 3
  have h_step_39170 : (1 : ℝ) ≤ ρ := hρ
  have h_step_733 : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h_step_39170
  have h_step_36804 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have aux_sym_2439 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := mul_nonneg h.aux_sym_9855.le (by linarith [h.fld_360])
  have hlt' : s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ ρ * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := le_mul_of_one_le_left hlt h_step_39170
  have eqv : Eqv (auxDef_9476 s.aux_sym_9989 ρ yo : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F) := zmod_lem_102 s.aux_sym_9989 ρ hS.eqv
  have up := zmod_lem_13 hj hS.eqv hP (by linarith) s.aux_sym_9989 ρ
  obtain ⟨E₁, h_step_52253, h_step_3936, h_step_19780⟩ := aux_lem_16378 (V := aux_sym_4713 (p ^ n) (aux_sym_1850 X')) iX.symm (by aux_lem_18450) h_step_26637
  replace h_step_19780 := h_step_19780.trans h_step_15578
  have d₁ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_log_lem_14 hj h hS (ρ := ρ) hq hP (by linarith [h.aux_le_lem_10697]) (by linarith) h_step_15480 h_step_52253 h_step_3936.symm
    (h_step_19780.trans (by linarith))
  have hν : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (auxDef_9476 s.aux_sym_9989 ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [aux_eq_lem_15024 eqv hE h_step_52253]
    refine (aux_le_lem_2125 _ _).trans ((add_le_add aux_sym_6589 ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := aux_sym_5167.aux_sym_2357.of_zmod_lem_204 hj h hS h_step_8840 hρ (D := 3 * ρ * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) (fun E E' hE h_step_42058 => by
    refine (aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871]
    linarith [aux_sym_5167.aux_sym_2357.le_of_zmod_lem (W := W) h h_step_42058, mul_le_mul_of_nonneg_left (aux_sym_5167.aux_sym_2357.aux_le_lem_5166 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam)
    (h.aux_le_lem_9615.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h_step_39170)) up
    (fun E E' hE => by simpa only [mul_smul] using dist_le_of_zmod_lem_17 hj hS.eqv hP (by linarith) s.aux_sym_9989 ρ hE)
    (D := 3 * ρ * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) (fun E E' hE h_step_42058 => by
      refine (aux_le_lem_3726 _ _).trans ?_
      rw [mul_smul, aux_eq_lem_14871 ρ]
      linarith [show aux_sym_2804 (s.lam.toNNReal • aux_sym_9505 W E) ≤ _ from aux_sym_5167.aux_sym_2357.le_of_zmod_lem h hE,
        mul_le_mul_of_nonneg_left (aux_sym_5167.aux_sym_2357.aux_le_lem_2839 (T := T) h hj h_step_42058) ρ.coe_nonneg]) hν
  refine ⟨auxDef_9476 s.aux_sym_9989 ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 eqv up h_step_52253 hE.1
    ((aux_le_lem_2945 h_step_19780 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.aux_le_lem_2674 (ϱ := s.aux_sym_9989) (by rw [h.aux_eq_lem_372]; linarith [h.aux_sym_9855])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end aux_sym_4249.aux_sym_1256.AuxNs1721
