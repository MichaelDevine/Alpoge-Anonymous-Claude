module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs570CombinatoricsGraphEqPart2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

variable {k : Type} [Field k]

theorem deriv_nat_deg_ne_zero_lem_2 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem nat_deg_le_lem_48 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * natDegDef_16 f g := by
  have hf := nat_deg_le_lem_150 f g
  have hg := coeff_nat_deg_le_lem_52 f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (natDegDef_16 f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (natDegDef_16 f g) = g.coeff (natDegDef_16 f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ natDegDef_16 f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = natDegDef_16 f g ∨ natDegDef_16 f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [deriv_nat_deg_ne_zero_lem_2]
  have := natDegree_wronskian_lt_add hW'
  rw [deriv_nat_deg_ne_zero_lem_2] at this
  omega

theorem core_arithmetic_le_lem_1824 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≤ valPrimeSpectrumDef_6 v (2 * natDegDef_16 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [combinatorics_graph_eq_lem_6290, nat_deg_eq_lem_32, nat_deg_eq_lem_32]
    have h1 := nat_deg_le_lem_48 hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := coeff_nat_deg_le_lem_52 f g
    omega
  | coe c =>
    rw [nat_deg_eq_lem_40, nat_deg_le_lem_122, nat_deg_le_lem_122]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← deriv_nat_deg_ne_zero_lem_2 f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem card_sum_le_lem_130 {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) + 2 ≤ 2 * natDegDef_16 f g + N.card := by
  have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_48 hW
  have hsum := sum_le_of_nat_deg_lem hW (show (wronskian f g).natDegree ≤ 2 * natDegDef_16 f g - 2 by omega) N
  have hle : ∑ v ∈ N, valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 v f g) ≤
      ∑ v ∈ N, (valPrimeSpectrumDef_6 v (2 * natDegDef_16 f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => core_arithmetic_le_lem_1824 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem core_arithmetic_eq_of_card_lem_12 {f g : k[X]} (hD : natDegDef_16 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, valPrimeSpectrumDef_6 v 1 (convexMeasureDef_430 v f g) ≠ 0) : g = f * X := by
  have hf := nat_deg_le_lem_150 f g
  have hg := coeff_nat_deg_le_lem_52 f g
  rw [hD] at hf hg
  by_contra coeff_ne_zero_of_val_lem
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have h_abs_le_hyp_186 : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ valPrimeSpectrumDef_6 v 2 (g - f * X) := by
    intro v core_arithmetic_eq_lem_15176
    have hv' := hfix v core_arithmetic_eq_lem_15176
    induction v using OnePoint.rec with
    | infty =>
      rw [combinatorics_graph_eq_lem_6290, nat_deg_eq_lem_32] at hv'
      rw [nat_deg_eq_lem_32]
      have := h_abs_le_hyp_186 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [nat_deg_eq_lem_40, nat_deg_le_lem_122] at hv'
      rw [nat_deg_le_lem_122]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := sum_le_of_nat_deg_lem hP (h_abs_le_hyp_186 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
