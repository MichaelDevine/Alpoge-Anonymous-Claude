module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogSqrt6
public import Proofs.Finset.ExpLogNnrealEq5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.ExpLogNs26

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259 aux_sym_10207.AuxNs259.AuxNs1498

open Classical

theorem aux_lem_19225 {c c' : ℕ} {Θ h η : ℝ} {sc : AuxStruct286} {n M M' : ℕ} (hs : AuxNs4950 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : LogStruct c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  aux_sym_4386 := by rw [hn]; exact hs.aux_sym_4386
  hT := hs.hT
  aux_sym_10092 := hs.aux_sym_10092
  aux_sym_6187 := hs.aux_sym_6187
  fld_2754 := by rw [hn]; exact hs.fld_2754

theorem exp_le_lem_33 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 10000) : Real.exp (logDef_54 η * η) ≤ 2 := by
  have h1 : (logDef_54 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logDef_54; exact (Int.ceil_lt_add_one _).le
  have h2 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (logDef_54 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem aux_le_lem_4738 {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ logDef_54 η := by
  unfold logDef_54
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem aux_le_lem_978 (a : aux_sym_2427) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 10000) (m : ℕ) :
    aux_sym_2427.wt a η m 0 (logDef_54 η) ≤ m := by
  calc aux_sym_2427.wt a η m 0 (logDef_54 η) ≤ m * (Real.exp (logDef_54 η * η) - 1) :=
        exp_le_lem_275 a ha hη.le m (aux_le_lem_4738 hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [exp_le_lem_33 hη h_step_21851]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem aux_le_lem_2208 (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : aux_sym_2427.aux_decl_583 f j k ≤ 1 := by
  unfold aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem card_lem_20 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (h_step_21851 : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold logCardSumDef_2
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_12338 : ∀ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := aux_le_lem_978 (auxDef_4878 m f α) (fun j k => aux_le_lem_2208 _ j k) hη h_step_21851 m
    have hw0 := aux_le_lem_7761 (auxDef_4878 m f α) hη.le m 0 (logDef_54 η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) aux_sym_5417
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_step_12338 α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
