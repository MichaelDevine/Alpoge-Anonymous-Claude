import Proofs.CoreArithmetic.Bounded2CoreArithmeticLePart26
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem log_le_of_prime_lem_26 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) (hR : CombinatoricsGraphNs294 K dep τ)
    {R : CoreArithmeticLawsNs K dep τ} {q : Nat.Primes} {m : ℕ} (hg : CoreArithmeticNs3170 R q m) (l : ι) :
    τ l * K.J ≤ (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.combinatorics_graph_mem_of_ideal_lem_6 l
  have hcast : ((m * core_arithmetic_le_lem_14 K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (core_arithmetic_le_lem_14 K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_eq_hyp_6500 := hN.IsSchemesCurvesNeZeroPred10.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.core_arithmetic_eq_lem_2562
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.core_arithmetic_eq_lem_16542 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.core_arithmetic_le_lem_16 hN.core_arithmetic_le_lem_4924.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 60).le
  have h_le_hyp_4022 : 0 ≤ K.L := hN.core_arithmetic_lt_lem_774.le
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have core_arithmetic_eq_lem_1284 : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_lt_hyp_2170 : (0 : ℝ) ≤ core_arithmetic_le_lem_14 K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (core_arithmetic_le_lem_14 K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_le_hyp_5712 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_lt_hyp_2170, mul_le_mul_of_nonneg_right h3 h_le_hyp_5712,
      mul_le_of_le_one_left polynomial_rings_eq_lem_496 core_arithmetic_eq_lem_1284]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) core_arithmetic_eq_lem_1284
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_lt_hyp_2170,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) h_le_hyp_4022,
      mul_le_mul_of_nonneg_right hp h_le_hyp_4022]

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_21410 (hR : CombinatoricsGraphNs294 K dep τ) :
    CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) fun β => (Sum.inr (β, true) : MatrixLinearNs1568 K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.inj_eq_lem_582 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.inj_eq_lem_582
    (show ArtinGaloisStruct12 K dep τ (β, false) = ArtinGaloisStruct12 K dep τ (β', true) from h))).2

private theorem exp_abs_le_of_prime_lem (hN : K.CoreArithmeticNs1444) (hR : CombinatoricsGraphNs294 K dep τ) {R : CoreArithmeticLawsNs K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : CoreArithmeticNs3170 R q m) {z : ι → K.C → ℤ}
    (hz : IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z) (β : WittSubspaceNs122 dep) (I : K.C) :
    |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| * Real.exp (matrix_linear_le_lem_4 K dep τ (Sum.inr (β, true)) + K.val_fld_6270) ≤
      Real.exp (matrix_linear_le_lem_4 K dep τ (ArtinGaloisStruct12 K dep τ (β, false)) - K.IsTensorLiouvilleLtPred I) := by
  have hX : matrix_linear_le_lem_4 K dep τ (Sum.inr (β, true)) = K.val_fld_6270 := rfl
  have hW : matrix_linear_le_lem_4 K dep τ (ArtinGaloisStruct12 K dep τ (β, false)) = K.val_fld_610 + (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L :=
    hR.prop_fld_2016 β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1) hN.core_arithmetic_lt_lem_774.le
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_eq_hyp_6500 := hN.IsSchemesCurvesNeZeroPred10.1
  have hzs := hN.IsSchemesCurvesNeZeroPred10.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) := Nat.cast_nonneg _
  have deriv_coeff_nat_deg_le_lem_6 : ((q : ℕ) : ℝ) ^ (m * core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
      Real.exp ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I)) :=
    (hz (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.exp_abs_eq_zero_lem _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.val_fld_6270 := by linarith [Real.add_one_le_exp K.val_fld_6270]
  calc |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| * Real.exp (K.val_fld_6270 + K.val_fld_6270)
      ≤ Real.exp K.val_fld_6270 * (Real.exp ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I)) * Real.exp (K.val_fld_6270 + K.val_fld_6270) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.val_fld_6270 + (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I) +
          (K.val_fld_6270 + K.val_fld_6270)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

private theorem core_arithmetic_eq_lem_2394 (hN : K.CoreArithmeticNs1444) (Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52) :
    MatrixLinearNs2764 (convexMeasureDef_90 1 Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ 0) Z) K.π := by
  have e1 : convexMeasureDef_90 1 Z = Z := rfl
  have e2 : matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ 0) Z = Z := by
    funext x ω
    simp [matrix_linear_exists_lem_20, coreArithmeticDef_1942, coreArithmeticDef_2272]
  rw [e1, e2]
  simp [MatrixLinearNs2764, PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem, hN.normDef_24.1.le]

private theorem core_arithmetic_prop_lem_3422 (h_eq_hyp_9522 : CoreArithmeticStruct216 K dep τ) {R : CoreArithmeticLawsNs K dep τ} {g : SchemesCurvesNs400}
    {z : ι → K.C → ℤ} {p : ℝ} (h : MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) p) :
    MatrixLinearNs2764 (convexMeasureDef_90 g R.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) R.F) p := by
  have mvpoly_poly_coeff_eq_lem_106 := Arithmetic2.E.core_arithmetic_eq_lem_19060.2.2.2.2.1 _ _ _ h
    (fun (α : MatrixLinearNs1586 dep × K.C) v => v (Prod.map (ArtinGaloisStruct12 K dep τ) id α))
  have e : matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) R.F =
      fun α ω => matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z (Prod.map (ArtinGaloisStruct12 K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_eq_hyp_9522.prop_fld_1738 z fun x => R.Z x ω) α).symm
  rw [e]
  exact mvpoly_poly_coeff_eq_lem_106

theorem core_arithmetic_eq_lem_6042 : IsCoreArithmeticEqPred154 := by
  intro h_step_hyp_53930 h_mem_hyp_232 h_card_le_hyp_130 A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_step_hyp_53930 K dep τ hN hS
  have h_eq_hyp_9522 := h_mem_hyp_232 K dep τ hN hS
  refine ⟨fun l => log_le_of_prime_lem_26 hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : SchemesCurvesNs400, IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z →
      MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((h_card_le_hyp_130 K hN).2 R.Z (matrix_linear_le_lem_4 K dep τ) R.val_fld_160 hR.card.1).2.2
        (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (core_arithmetic_eq_lem_21410 hR) (fun _ => le_rfl) (exp_abs_le_of_prime_lem hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold MatrixLinearNs2764 at hg' ⊢
      exact hg'.trans (by linarith [hN.normDef_24.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : MatrixLinearNs2764 (convexMeasureDef_90 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact core_arithmetic_eq_lem_2394 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  refine ⟨fun l hl => funext fun I => hN.core_arithmetic_eq_zero_of_exp_abs_lem (c := (2 : ℕ)) (I := I) (log_lt_of_prime_lem_2 hN hR hg hl)
    (by norm_num) ?_, key, core_arithmetic_prop_lem_3422 h_eq_hyp_9522 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
