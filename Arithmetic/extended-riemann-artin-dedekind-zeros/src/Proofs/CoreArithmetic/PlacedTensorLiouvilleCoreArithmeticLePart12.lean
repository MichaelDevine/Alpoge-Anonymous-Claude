module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSumPart4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclid2Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCoreArithmeticLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCardAbsSumPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552 CoreArithmeticNs1708

private theorem core_arithmetic_le_lem_2328 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : LogPlacedTensorCost Λ} (hF : F.IsTensorLiouvilleEqPred18)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 S (tensorKronecker (tensorPower a T₁) (tensorPower β T₂))) :
    F.val (core_arithmetic_eq_lem_4396 S id) ≤ a * F.val (core_arithmetic_eq_lem_4396 T₁ id) + β * F.val (core_arithmetic_eq_lem_4396 T₂ id) := by
  refine (LogPlacedTensorCost.TensorLiouvilleNs16.le' hF ((h₁.1.tensorPower a).tensorKronecker (h₂.1.tensorPower β))
    (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h₁.2 a) (core_arithmetic_ne_zero_lem_650 h₂.2 β)) h id).trans ?_
  exact (F.tensor_liouville_le_lem_8 _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem core_arithmetic_prop_of_log_card_lem_18 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ} (hL : MatrixLinearNs30 L e b)
    (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : IsLogCardSumLePred4 ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : IsCoreArithmeticLePred472 ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.IsTensorLiouvilleEqPred18)
    (hc₁ : ∀ D : (CoreArithmeticNs2748 → Q) → ℚ,
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (expDef_2 (IsAbsIffPred6 m) IsTensorLiouvilleLtPred6 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (core_arithmetic_eq_lem_4396 (L 0) euclidDef_2) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, h_le_hyp_12454, hD0, h_step_hyp_43102⟩ := matrix_eq_lem_1502 (L 0)
  have h₁ : Integral (card_le_lem_4 m D) ∧ card_le_lem_4 m D ≠ 0 := ⟨tensor_liouville_ne_zero_lem_18 h_le_hyp_12454, tensor_liouville_ne_zero_lem_4 hm hD0⟩
  have h := core_arithmetic_le_lem_2328 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hF coreArithmeticDef_968) h₁
    ⟨core_arithmetic_ne_zero_lem_584, core_arithmetic_ne_zero_lem_422 (core_arithmetic_ne_zero_lem_218 hm)⟩ (core_arithmetic_prop_lem_74 hL h_sum_hyp_8
      (fun _ _ hh p G => core_arithmetic_prop_of_sum_lem_52 hb hm hh hε hu L (fun G y => (h_step_hyp_43102 _ G y).ge) p G) h₁
      ⟨core_arithmetic_ne_zero_lem_584, core_arithmetic_ne_zero_lem_422 (core_arithmetic_ne_zero_lem_218 hm)⟩ hε hm hβ)
  have h0 := log_card_le_lem_2 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [h_step_hyp_43102])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem log_card_abs_le_lem_4 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsTensorLiouvilleEqPred18 →
      ∀ (D : (CoreArithmeticNs2748 → Q) → ℚ) (Z : (CoreArithmeticNs2748 → Q) → ℤ),
      (∀ z, |(coreArithmeticDef_1280 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_le_hyp_5024⟩ := ((log_card_sum_le_lem_80 hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := witt_subspace_prop_lem_4 hm
  have hr := core_arithmetic_le_lem_6084 (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈IsCoreArithmeticLePred472 ε' m q (ρ + 2) + 1⌉₊
  have h_le_hyp_1730 : (β : ℝ) ≤ IsCoreArithmeticLePred472 ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ IsCoreArithmeticLePred472 ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have h_le_hyp_5894 : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have h_eq_hyp_6320 : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le h_eq_hyp_6320)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := card_prop_of_abs_lem_4 h_le_hyp_5894 hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_eq_hyp_6320 (Nat.le_ceil K))
  have hV := core_arithmetic_prop_of_log_card_lem_18 (ρ := ρ) (β := β) hS (exp_le_lem_82 (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [IsCardAbsSumLePred2, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 h_le_hyp_5024)
  set L := Real.log (Fintype.card Q)
  have h_le_hyp_4022 : 0 ≤ L := Real.log_natCast_nonneg _
  have h_step_hyp_48100 : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have h_step_hyp_54732 := mul_le_mul_of_nonneg_right h_le_hyp_1730 h_le_hyp_4022
  unfold IsCoreArithmeticLePred472 at h_step_hyp_54732
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) h_le_hyp_4022, mul_nonneg hε.le h_le_hyp_4022]

end PlacedTensorLiouville
