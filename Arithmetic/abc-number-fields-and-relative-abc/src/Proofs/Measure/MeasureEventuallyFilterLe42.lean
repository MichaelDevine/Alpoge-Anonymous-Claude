import Proofs.Measure.MeasureMatrixDetLe
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureEventuallyFilter24
import Proofs.Measure.MeasureEventuallyFilterLe23

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_6 (hA : aux_decl_646 d C) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧
        (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤
        s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 *
          (∑ v, aux_sym_2804 (E.z v).aux_sym_2728 - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_19 (8 * C) (aux_sym_5167.aux_sym_2357.aux_le_lem_3900 C),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hC h1 k E R Q hQ hR hg
        hH hk hR'
  refine (log_sum_le_lem_29 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logDef_7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logDef_7
    positivity
  calc (k + 1) * logDef_7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact aux_le_lem_5816 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_7048 (C₁ : ℝ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
        Real.log Q ≤ C₁ * s.J →
    AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_9 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 (2 * C₁ + 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_7790 C₁),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s hn hC h2 ⟨ht, aux_sym_3877, h_step_17263⟩ k Q hQ hk aux_sym_5417
  have hl : 0 < s.lam := by linarith
  have aux_sym_5952 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, AuxNs6603 (s.aux_sym_1530 2) fun p : aux_sym_4191 C₀ s.J =>
      ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine AuxNs6603.aux_lem_5863 (by omega) ?_
    have aux_sym_6589 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_step_17263)
    have aux_sym_10642 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.aux_sym_1530 2 * s.J ^ 9 := by
      rw [Sc.aux_sym_1530, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ aux_sym_5952 (by norm_num)
    have h₃ : 0 ≤ s.aux_sym_1530 2 := by unfold Sc.aux_sym_1530; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.aux_sym_1530 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (AuxNs6603.aux_lem_4033 one).mono ?_ fun _ h => h
  calc k * s.aux_sym_1530 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.aux_sym_1530; gcongr
    _ = s.aux_sym_1530 1 := by unfold Sc.aux_sym_1530; field_simp
include hA
end aux_sym_4249.aux_sym_1256.AuxNs284
