import Proofs.WittSubspace.CoreArithmeticNs156SumExistsPred48Part2
import Proofs.WittSubspace.WittSubspaceNs404Matrix228

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
open Arithmetic2.E.CoreArithmeticNs156
open WittJetPolynomials WittJetPolynomials.Count2

theorem coreArithmeticDef_452 : IsArtinGaloisEqPred1396 := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold coreArithmeticDef_2210 at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h_eq_hyp_1048 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have val_fld_2864 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with h_step_hyp_5108
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [h_step_hyp_5108, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have h_step_hyp_21172 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have matrix_linear_eq_lem_13028 : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 h_step_hyp_21172.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) matrix_linear_eq_lem_13028 two_ne_zero
  have h_step_hyp_16180 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, h_has_deriv_hyp_4⟩ := matrix_linear_exists_lem_1410 (n := n) (m := m) hp hx1
  set F := mass_2 (n := n) (m := m) (z ^ 2) (wittSubspaceDef_598 p) (fun _ => True) with h_step_hyp_33128
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (fun a => a.wt (wittSubspaceDef_654 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := polynomial_rings_prop_lem_974 (l := l) hp h_step_hyp_16180 hT i
    apply witt_subspace_prop_lem_2 l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h_eq_hyp_1048]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p) (fun a => a.wt (wittSubspaceDef_654 p i) < l * T))
        = 2 ^ (l + b) * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p) (fun a => a.wt (wittSubspaceDef_654 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => a.wt (wittSubspaceDef_654 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i)) ≤ 2 * F := by
    intro i
    have hu := convex_measure_eq_of_zmod_lem_256 (u := h + c') hp hz h4.le i
    apply witt_subspace_prop_lem_2 h
    have hmono := fin_place_log_sum_exists_lem_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittSubspaceDef_654 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i)))
        = 2 ^ (h + c') * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => 2 * (h + c') * T < a.wt (wittSubspaceDef_654 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h_eq_hyp_1048, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have matrix_linear_le_lem_2088 : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := polynomial_rings_prop_lem_1032 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := fin_place_log_sum_exists_lem_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wittSubspaceDef_1018 p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wittSubspaceDef_1018 p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wittSubspaceDef_1018 p i0)) with hS
    have val_fld_1674 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply witt_subspace_prop_lem_2 (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wittSubspaceDef_1018 p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (fun a => a.wt (wittSubspaceDef_654 p i) < l * T)) ≤ F := by
    apply witt_subspace_prop_lem_2 b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => a.wt (wittSubspaceDef_654 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => a.wt (wittSubspaceDef_654 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i))) ≤ F := by
    apply witt_subspace_prop_lem_2 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have witt_subspace_eq_lem_2272 : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0))) ≤ F := by
    apply witt_subspace_prop_lem_2 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass_2 (m := m) (z ^ 2)
          (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * mass_2 (m := m) (z ^ 2)
          (wittSubspaceDef_308 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => matrix_linear_le_lem_2088 e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sum_eq_lem_1284]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) witt_subspace_eq_lem_2272
  have complex_analytic_lt_lem_12 : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 h_has_deriv_hyp_4 (by norm_num)
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => a.wt (wittSubspaceDef_654 p i) < l * T)
        + ∑ i : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_598 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittSubspaceDef_654 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass_2 (m := m) (z ^ 2) (wittSubspaceDef_308 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wittSubspaceDef_1018 p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd complex_analytic_lt_lem_12 (not_lt.2 this)

end Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812

end

end

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
open Arithmetic2.E.CoreArithmeticNs156

open WittJetPolynomials WittJetPolynomials.WittSubspacePolyNs in
theorem witt_subspace_eq_lem_608 : IsWittSubspaceEqPred1352 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 (A := CombinatoricsGraphNs4 n m) (C := Option (Fin q) × IsMvpolyPolyIdealExistsPred180 p n m l c T)
    (k := k) (fun a => a.wt (wittSubspaceDef_598 p)) (fun cc => core_arithmetic_eq_of_matrix_lem_476 p n m l c T cc.2) hx0 hx1
    (by rw [sum_eq_lem_2632]; simpa [mass_2] using hx)
    (fun cc a' => matrixDef p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => witt_subspace_le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrixDef p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrixDef p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem u, witt_subspace_ne_zero_lem_88 hu0, supp_abs_le_lem u, ?_, fun b i => witt_subspace_prop_lem_944 (hsome b) i,
    fun b e i0 i => mvpoly_poly_prop_of_witt_lem_6 (B' b) e i0 i (core_arithmetic_prop_of_prime_zmod_lem_10 (hsome b) i),
    fun b e i0 => mvpoly_poly_sum_prop_lem_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := witt_subspace_eq_of_mvpoly_poly_lem_136 (supp_abs_le_lem u) hd
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, a.wt (wittSubspaceDef_654 p i) ≤ (l + c) * T := fun i => by
    have := witt_subspace_prop_lem_944 hnone i (IsCoreArithmeticEqPred10 a) (by rwa [core_arithmetic_eq_lem_248, witt_subspace_eq_lem_1172])
    rwa [supp_exists_lem_42] at this
  rw [supp_exists_lem_42, sum_eq_lem_1808]
  calc ∑ i, a.wt (wittSubspaceDef_654 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => mvpoly_poly_ideal_exists_lem_42 i
    _ = n * ((l + c) * T) := by simp

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem witt_subspace_eq_lem_2812 : IsWittSubspaceEqPred892 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (WittSubspaceNs404.matrixDef_228 (WittVector p K))
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have val_fld_2864 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), witt_subspace_iff_lem_44.2 ⟨fun i => supp_iff_lem_50.2 fun a ha => ?_, ?_⟩⟩
  · have mvpoly_poly_ideal_exists_lem_42 := hP.up 0 i
    rw [show WittSubspaceNs404.matrixDef_228 (WittVector p K) 0 = 1 from rfl, WittJetPolynomials.core_arithmetic_eq_lem_248, WittJetPolynomials.witt_subspace_eq_lem_1172] at mvpoly_poly_ideal_exists_lem_42
    have hinj : Function.Injective fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := mvpoly_poly_ideal_exists_lem_42 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [WittSubspaceNs404.witt_subspace_eq_lem_2946, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he matrix_linear_eq_lem_4016
    refine witt_subspace_iff_lem_34.2 fun I a ha => ?_
    have h := WittSubspaceNs404.witt_subspace_le_of_witt_supp_lem hP v (Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg val_fld_2864 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812

end

end
