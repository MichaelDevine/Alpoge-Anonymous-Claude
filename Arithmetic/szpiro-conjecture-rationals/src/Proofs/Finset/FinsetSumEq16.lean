module

public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open Finset

private theorem sum_eq_lem_118 {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem sum_le_lem_21 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_step_53725 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have aux_sym_2555 (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            aux_sym_2555 n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_eq_lem_118 (by simp [hc₀]) N
      _ ≤ M := h_step_53725 N
  exact ⟨summable_of_sum_range_le aux_sym_2555 hrange, Real.tsum_le_of_sum_range_le aux_sym_2555 hrange⟩

private theorem of_sum_lem_29 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_step_53725 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (sum_le_lem_21 hc₀ h_step_53725).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem sum_le_lem_62 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_step_53725 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, h_step_56129⟩ := sum_le_lem_21 hc₀ h_step_53725
  have habs := of_sum_lem_29 hc₀ h_step_53725
  have h_step_50514 : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← sum_eq_lem_118 hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have aux_sym_5406 : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow h_step_50514.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg h_step_50514.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have h_step_20386 : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have h_step_1202 : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) h_step_20386
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail h_step_20386 (h_step_1202.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := h_step_56129

theorem aux_lem_11993 : auxDef_11588 := by
  intro hmul h_step_53725 h_step_6903 h_step_22428 f hf
  obtain ⟨hc₀, hc₁, h_step_41487⟩ := hmul f hf
  have habs := of_sum_lem_29 hc₀ (h_step_53725 f hf)
  have hlocal (p : Nat.Primes) : ∑' e, auxDef_8328 f (p ^ e) = auxDef_427 f p := by
    unfold auxDef_427
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (h_step_22428 f p h23).1.tsum_eq
    · exact (h_step_6903 f p p.2 (not_lt.1 hp)).1.tsum_eq
  have aux_sym_8200 : HasProd (fun p : Nat.Primes => auxDef_427 f p) (∑' n, auxDef_8328 f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => h_step_41487 m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨aux_sym_8200.multipliable, fun Y hY => ?_⟩
  rw [aux_sym_8200.tprod_eq]
  exact sum_le_lem_62 hc₀ (h_step_53725 f hf) hY

end AuxNs3019.AuxNs531
