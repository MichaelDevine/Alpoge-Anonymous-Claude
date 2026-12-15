import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.ComplexAnalytic.ComplexAnalyticNs84ComplexAnalyticEq
import Proofs.CoreArithmetic.ComplexAnalyticNs84Cont66

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P
namespace CombinatoricsGraphNs316

open Polynomial Filter Topology

noncomputable section

theorem combinatorics_graph_ne_zero_lem_474 {u : CoreArithmeticNs16} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem combinatorics_graph_ne_zero_lem_138 (n : ℕ) (hn : n ≠ 0) : (n : CoreArithmeticNs16) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem combinatorics_graph_eq_lem_812 (f : CoreArithmeticNs16) : matrix_linear_ne_zero_lem_412 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : MatrixLinearNs1222) = ((g : ℂ → ℂ) : MatrixLinearNs1222)
  congr 1
  funext t
  simp

theorem deriv_le_lem_10 (h0 : CoreArithmeticNs20) (e e' : ℕ+) : (matrix_linear_ne_zero_lem_412 e').comp (matrix_linear_ne_zero_lem_412 e) = matrix_linear_ne_zero_lem_412 (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem deriv_le_lem_16 (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root witt_subspace_prop_of_mvpoly_poly_lem_138, h1]
    omega

theorem combinatorics_graph_exists_lem_364 (h0 : CoreArithmeticNs20) (h1 : PolynomialRingsNs244) (ν : ℕ) :
    ∀ (F : CoreArithmeticNs16[X]) (sumDef_200 : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity sumDef_200 = ν → 0 < ν →
      ∃ (e : ℕ+) (y : CoreArithmeticNs16), ev y = sumDef_200 ∧ (F.map (matrix_linear_ne_zero_lem_412 e)).IsRoot y := by
  classical
  have : IsDomain CoreArithmeticNs16 := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F sumDef_200 hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity sumDef_200 = 1 := by
    rw [← iterate_derivative_map, deriv_le_lem_16 _ _ _ (by omega), hν]
    omega
  obtain ⟨core_arithmetic_le_lem_1694, hy1, hr1⟩ := h1 _ sumDef_200 hd
  obtain ⟨G, hG⟩ : ∃ G : CoreArithmeticNs16[X], G = taylor core_arithmetic_le_lem_1694 F := ⟨_, rfl⟩
  have h_step_hyp_51324 : G.map ev = taylor sumDef_200 (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have h_ne_zero_hyp_1506 : taylor sumDef_200 (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have matrix_linear_mem_lem_1702 : (taylor sumDef_200 (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have h_lt_hyp_1584 : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [h_step_hyp_51324]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have h_step_hyp_55302 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [h_step_hyp_51324, ← matrix_linear_mem_lem_1702]; exact trailingCoeff_nonzero_iff_nonzero.mpr h_ne_zero_hyp_1506
    rwa [coeff_map] at h2
  have polynomial_rings_lt_lem_106 : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval core_arithmetic_le_lem_1694 = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (combinatorics_graph_ne_zero_lem_138 _ (Nat.factorial_ne_zero _))
  by_cases h_step_hyp_49946 : G.coeff 0 = 0
  · refine ⟨1, core_arithmetic_le_lem_1694, hy1, ?_⟩
    have hm : F.map (matrix_linear_ne_zero_lem_412 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext combinatorics_graph_eq_lem_812
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h_step_hyp_49946
  choose! k u hu hku using h0.2.1
  have h_step_hyp_48054 : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h_step_hyp_49946⟩
  obtain ⟨convexMeasureDef_642, h_step_hyp_27216, artin_galois_exists_of_submodule_matrix_lem⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, h_step_hyp_48054⟩
  have h_ne_zero_hyp_608 : convexMeasureDef_642 < ν := Finset.mem_range.mp (Finset.mem_filter.mp h_step_hyp_27216).1
  have h_le_hyp_2918 : G.coeff convexMeasureDef_642 ≠ 0 := (Finset.mem_filter.mp h_step_hyp_27216).2
  obtain ⟨p, u0, hu0, h_step_hyp_49666, h_le_hyp_4142⟩ : ∃ (p : ℕ) (u0 : CoreArithmeticNs16), IsUnit u0 ∧ G.coeff convexMeasureDef_642 = tendstoDef_4 ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - convexMeasureDef_642) := by
    refine ⟨k (G.coeff convexMeasureDef_642), u (G.coeff convexMeasureDef_642), hu _ h_le_hyp_2918, hku _ h_le_hyp_2918, ?_⟩
    intro l hl matrix_linear_ne_zero_lem_686
    have h := artin_galois_exists_of_submodule_matrix_lem l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, matrix_linear_ne_zero_lem_686⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - convexMeasureDef_642))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := h_lt_hyp_1584 convexMeasureDef_642 h_ne_zero_hyp_608
      rw [h_step_hyp_49666, h, pow_zero, one_mul] at h3
      exact combinatorics_graph_ne_zero_lem_474 hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - convexMeasureDef_642 := ⟨⟨ν - convexMeasureDef_642, by omega⟩, rfl⟩
  have h_exists_hyp_120 : ∀ l, ∃ c : CoreArithmeticNs16, tendstoDef_4 ^ (p * ν) * c = matrix_linear_ne_zero_lem_412 e (G.coeff l) * tendstoDef_4 ^ (p * l) := by
    intro l
    by_cases matrix_linear_ne_zero_lem_686 : G.coeff l = 0
    · exact ⟨0, by rw [matrix_linear_ne_zero_lem_686, map_zero, mul_zero, zero_mul]⟩
    by_cases h_le_hyp_11110 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_le_hyp_11110
      exact ⟨matrix_linear_ne_zero_lem_412 e (G.coeff (ν + d)) * tendstoDef_4 ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := h_le_hyp_4142 l hl matrix_linear_ne_zero_lem_686
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - convexMeasureDef_642) + p * l := Nat.add_le_add_right hm _
          _ = (ν - convexMeasureDef_642) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨tendstoDef_4 ^ d * matrix_linear_ne_zero_lem_412 e (u (G.coeff l)), ?_⟩
      have hgl := hku _ matrix_linear_ne_zero_lem_686
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, combinatorics_graph_eq_lem_2934, ← pow_mul]
      calc tendstoDef_4 ^ (p * ν) * (tendstoDef_4 ^ d * matrix_linear_ne_zero_lem_412 e (u (G.coeff l)))
          = tendstoDef_4 ^ (p * ν + d) * matrix_linear_ne_zero_lem_412 e (u (G.coeff l)) := by ring
        _ = tendstoDef_4 ^ ((e : ℕ) * k (G.coeff l) + p * l) * matrix_linear_ne_zero_lem_412 e (u (G.coeff l)) := by rw [← hd]
        _ = tendstoDef_4 ^ ((e : ℕ) * k (G.coeff l)) * matrix_linear_ne_zero_lem_412 e (u (G.coeff l)) * tendstoDef_4 ^ (p * l) := by ring
  choose c hc using h_exists_hyp_120
  have htne : ∀ n : ℕ, tendstoDef_4 ^ n ≠ 0 := fun n => pow_ne_zero n combinatorics_graph_ne_zero_lem_342
  have h_step_hyp_32808 : c ν = matrix_linear_ne_zero_lem_412 e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (matrix_linear_ne_zero_lem_412 e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have h_step_hyp_1368 : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [polynomial_rings_lt_lem_106, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have h_step_hyp_47578 : c convexMeasureDef_642 = matrix_linear_ne_zero_lem_412 e u0 := by
    have h2 := hc convexMeasureDef_642
    rw [h_step_hyp_49666, map_mul, map_pow, combinatorics_graph_eq_lem_2934, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * convexMeasureDef_642 = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel h_ne_zero_hyp_608.le]
    have h4 : tendstoDef_4 ^ (p * ν) * c convexMeasureDef_642 = tendstoDef_4 ^ (p * ν) * matrix_linear_ne_zero_lem_412 e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : tendstoDef_4 ^ (p * ν) * c (ν + d + 1) =
        tendstoDef_4 ^ (p * ν) * (matrix_linear_ne_zero_lem_412 e (G.coeff (ν + d + 1)) * tendstoDef_4 ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, combinatorics_graph_eq_zero_lem_580,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have h_nat_deg_lt_hyp_8 : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : CoreArithmeticNs16[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have h_ne_zero_hyp_124 : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (h_nat_deg_lt_hyp_8 l (by omega)).symm
  have h_le_hyp_6318 : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, h_ne_zero_hyp_124]
  have h_coeff_ne_zero_hyp_10 : (H.map ev).coeff ν ≠ 0 := by rw [h_le_hyp_6318, h_step_hyp_32808, combinatorics_graph_eq_lem_956]; exact h_step_hyp_55302
  have h_ne_zero_hyp_194 : H.map ev ≠ 0 := fun h => h_coeff_ne_zero_hyp_10 (by rw [h, coeff_zero])
  have IsPolyCoeffNatDegLePred6 : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_le_hyp_6318]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero h_coeff_ne_zero_hyp_10
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree h_ne_zero_hyp_194, IsPolyCoeffNatDegLePred6]; exact_mod_cast hpos.ne')
  have h_lt_hyp_344 : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos h_ne_zero_hyp_194).mpr hz
  have h_lt_hyp_2150 : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff h_ne_zero_hyp_194).mp hcon
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact h_ne_zero_hyp_194 hq
    have h_step_hyp_9328 : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) polynomial_rings_eq_lem_1442, natDegree_pow,
        natDegree_X_sub_C, IsPolyCoeffNatDegLePred6] at h2
      omega
    have h_coeff_ne_zero_hyp_32 : q.coeff 0 ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (by rw [eq_C_of_natDegree_eq_zero h_step_hyp_9328, h, C_0])
    rw [eq_C_of_natDegree_eq_zero h_step_hyp_9328, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have norm_le_lem_26 := congrArg (fun P => P.coeff convexMeasureDef_642) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 norm_le_lem_26
    rw [h_le_hyp_6318, h_step_hyp_1368, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have h_step_hyp_21172 : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h h_coeff_ne_zero_hyp_32
    rw [h_le_hyp_6318, h_step_hyp_47578, combinatorics_graph_eq_lem_956, h_step_hyp_21172, neg_zero, zero_pow (by omega : ν - convexMeasureDef_642 ≠ 0), zero_mul,
      zero_mul] at norm_le_lem_26
    exact combinatorics_graph_ne_zero_lem_474 hu0 norm_le_lem_26
  obtain ⟨e', y2, hy2, norm_le_lem_480⟩ := ih _ h_lt_hyp_2150 H z h_ne_zero_hyp_194 rfl h_lt_hyp_344
  refine ⟨e' * e, matrix_linear_ne_zero_lem_412 e' (matrix_linear_ne_zero_lem_412 e core_arithmetic_le_lem_1694) + tendstoDef_4 ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, combinatorics_graph_eq_zero_lem_580, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, combinatorics_graph_eq_lem_956, combinatorics_graph_eq_lem_956, hy1]
  have h_dvd_hyp_186 : (G.map ((matrix_linear_ne_zero_lem_412 e').comp (matrix_linear_ne_zero_lem_412 e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (matrix_linear_ne_zero_lem_412 e').comp (matrix_linear_ne_zero_lem_412 e)) (p := G)
    omega
  have h_abs_hyp_8 : (H.map (matrix_linear_ne_zero_lem_412 e')).natDegree < N := by
    have h2 := natDegree_map_le (f := matrix_linear_ne_zero_lem_412 e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_ne_zero_hyp_124]
      exact h_nat_deg_lt_hyp_8 l hl
    omega
  have key : (G.map ((matrix_linear_ne_zero_lem_412 e').comp (matrix_linear_ne_zero_lem_412 e))).eval (tendstoDef_4 ^ (p * e') * y2) = 0 := by
    have h_step_hyp_12644 := norm_le_lem_480
    rw [IsRoot.def, eval_eq_sum_range' h_abs_hyp_8] at h_step_hyp_12644
    rw [eval_eq_sum_range' h_dvd_hyp_186]
    calc ∑ i ∈ Finset.range N, (G.map ((matrix_linear_ne_zero_lem_412 e').comp (matrix_linear_ne_zero_lem_412 e))).coeff i * (tendstoDef_4 ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, matrix_linear_ne_zero_lem_412 e' (tendstoDef_4 ^ (p * ν)) * ((H.map (matrix_linear_ne_zero_lem_412 e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, h_ne_zero_hyp_124, RingHom.comp_apply]
          have hci := congrArg (matrix_linear_ne_zero_lem_412 e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [combinatorics_graph_eq_lem_2934] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = matrix_linear_ne_zero_lem_412 e' (tendstoDef_4 ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (matrix_linear_ne_zero_lem_412 e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [h_step_hyp_12644, mul_zero]
  rw [← deriv_le_lem_10 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem poly_eq_lem_102 (h0 : CoreArithmeticNs20) (h1 : PolynomialRingsNs244) : IsPolyExistsPred30 := by
  intro F sumDef_200 hF hr
  exact combinatorics_graph_exists_lem_364 h0 h1 _ F sumDef_200 hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end CombinatoricsGraphNs316

theorem combinatorics_graph_eq_lem_5408 : IsPolyExistsPred30 := CombinatoricsGraphNs316.poly_eq_lem_102 complex_analytic_eq_lem_450 core_arithmetic_eq_lem_10318

end PolynomialRingsNs360.P
