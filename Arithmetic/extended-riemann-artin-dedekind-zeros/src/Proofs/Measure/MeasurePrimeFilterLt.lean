module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.Measure.MeasurePrimeFilter18
public import Proofs.Measure.MeasurableMeasureSubmodule6
public import Proofs.Prime.PrimeFinsetEq2
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasurePrimeNs8
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem nnreal_lt_lem_6 {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.aux_sym_122 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨aux_sym_2857, h_step_2826⟩ : ∃ aux_sym_2857 : ℝ, aux_sym_2857 = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have h_step_48201 : 0 < aux_sym_2857 := by rw [h_step_2826]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = aux_sym_2857 := ⟨⟨aux_sym_2857, h_step_48201.le⟩, rfl⟩
  have aux_sym_9176 : 0 < C := NNReal.coe_pos.mp (hC ▸ h_step_48201)
  refine ⟨C, aux_sym_9176, fun j i => ?_⟩
  have aux_sym_5024 : ∀ a, (C⁻¹ • y).step a = y.step (aux_sym_2857 * a) := by
    intro a
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero aux_sym_9176.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have h_step_48230 : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold AuxNs4561
  intro a
  rw [aux_sym_5024, aux_sym_5024]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.aux_sym_262 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) 0 (auxDef_820 p j a)) = 1 := by
      rw [show (fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) 0 (auxDef_820 p j a)) =
          fun a => (((1 : (aux_sym_7932 p)ˣ) : aux_sym_7932 p)) ^ auxDef_820 p j a from funext fun a => by simp [auxDef_8940]]
      exact N.aux_eq_lem_7654 p j
    rw [hφ, AuxStruct26.Sub.aux_eq_lem_13938]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have aux_sym_6640 : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have h_step_10419 : j = D + k := by omega
    have hper : AuxStruct325 p D fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a) := by
      intro b
      have hfl : auxDef_820 p j (b + 1 / (p : ℝ) ^ D) = auxDef_820 p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold auxDef_820
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [h_step_10419, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold auxDef_8940
      have h := AuxNs1007.aux_eq_lem_12522 (aux_sym_7932 p) p (-1 * (auxDef_820 p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (auxDef_820 p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * auxDef_820 p j b + -1 by ring] at h
      exact h.symm
    have h_step_55321 : AuxNs3632 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a) :=
      (AuxNs2534.aux_sym_1610 p j).map _
    have h_step_45126 := hfp D (by omega) _ h_step_55321 hper (aux_sym_2857 * a)
    refine h_step_45126.trans (y.anti ?_)
    have h_step_49761 : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [h_step_10419, pow_add]
    have h_step_44383 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [h_step_49761]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ aux_sym_2857 * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have aux_sym_514 : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ aux_sym_2857 := by rw [h_step_2826]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have aux_sym_8999 : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ aux_sym_2857 * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 h_step_48230.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have h_step_34892 : 2 * A < aux_sym_2857 * (i / (p : ℝ) ^ j) := by
      have h_step_49761 : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ h_step_49761 h_step_48230]
        linarith
      have h_step_4739 : aux_sym_2857 / (p : ℝ) ^ D₀ ≤ aux_sym_2857 * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq h_step_48201.le
      have hCA : 2 * A < aux_sym_2857 / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ h_step_49761, h_step_2826, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA h_step_49761.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) h_step_49761.le) (by linarith)
        have aux_sym_7858 : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases aux_sym_8976 : aux_sym_2857 * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ aux_sym_8976]
      exact le_top
    · have aux_sym_10764 : A < aux_sym_2857 * a := by nlinarith
      rw [hbot _ aux_sym_10764, AuxStruct26.Sub.aux_eq_lem_4588]
      exact bot_le

end aux_sym_10207.AuxNs829.MeasurePrimeNs8
