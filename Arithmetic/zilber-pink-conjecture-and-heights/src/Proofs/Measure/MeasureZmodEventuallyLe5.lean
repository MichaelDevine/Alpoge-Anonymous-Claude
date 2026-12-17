module
public import Proofs.Measure.MeasurePrimeEventuallyLe5
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasurePrimeEventuallyLe2
public import Proofs.Measure.MeasureMatrixDet33

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
section Data
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
variable {hc : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ}
end Data
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v))
end Exact
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_58 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_14 7 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_5952 p
  exact_mod_cast (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_7 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 8 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 6 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_6 hA h₀ (c + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_58 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 18 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 (6 + 6 * C) (aux_sym_5167.aux_sym_2357.aux_le_lem_2362 C),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s fib aux_sym_650 hl h_step_25284 aux_sym_5952 ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h_step_16647
  have aux_sym_7579 : 0 ≤ R := (aux_sym_6881 _).trans ((hy 0).range.aux_sym_9458 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_step_54285 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one aux_sym_7579]
  choose z fin aux_sym_5647 ht aux_sym_3679 mean using fun v => (hy v).aux_decl_82 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ := fun v => aux_iff_lem_984.1 (aux_sym_5647 v)
  obtain ⟨range, h_step_14776, h_step_26110⟩ := sum_le_lem_455 int fin
  have aux_sym_5734 := aux_eq_lem_12216 int fin
  have h_step_475 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_step_46820 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_step_1203 := sum_le_lem_391 hA int fin (one_le_pow₀ (by linarith)) h_step_475
  set E := auxDef_7696 z ρ int fin
  have h_step_47938 : |(E.aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_181| ≤ 6 := by
    rw [h_step_14776]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.aux_sym_2728 hA (aux_sym_279.aux_lem_29929 E.toAuxStruct29 fin (aux_sym_154 (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_step_1203.trans (add_le_add h_step_46820 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass _).trans (h_step_26110.trans ?_)
    have : ∀ v, aux_sym_2804 (z v) ≤ aux_sym_2804 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, aux_sym_3679 v, show aux_sym_2804 (z v) = dist (z v) 0 from rfl,
        show aux_sym_2804 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have aux_sym_3632 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.aux_sym_5734) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [aux_sym_5734, show E.H = 3 from rfl]
      push_cast at h_step_475 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_step_46820.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_5952 3])
    refine (fib E (by rw [aux_sym_5734]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_step_31934, e⟩ := zmod_exists_lem_3 p.1 (aux_sym_650 p) int fin
    have h₁ : dist (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_2728) (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 (6, 1)))) ≤ 6 :=
      (aux_lem_20003 _ _ _).trans ((dist_eq_lem_154 (L := A.M.Sub Unit) A.mass _).trans_le h_step_47938)
    have h₂ := (hp E' red (6, 1) h_step_31934).trans (anti (Nat.zero_le _))
    have h₃ := dist_sum_le_lem_22 p.1 (zmod_injective_lem (aux_sym_650 p)) (fun v => A.auxDef_6224 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.auxDef_6224 p.1 (z v)) (yb v) ≤ 2 + dist (A.auxDef_6224 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.auxDef_6224 p.1 (y v)) _).trans (by linarith [aux_lem_20003 p.1 (z v) (y v), aux_sym_3679 v])
    rw [e, Sc.aux_sym_1530, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end aux_sym_4249.aux_sym_1256.Lift
