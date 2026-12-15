module
public import Proofs.PolynomialRings.CurvesSubadditiveTensorNorm
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace Corollaries.Curves

open Polynomial

variable {k : Type} [Field k]

private def polyDef_42 (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem core_arithmetic_eq_lem_5102 (b : ℕ → k) (c : k) (n : ℕ) :
    polyDef_42 b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [polyDef_42, mul_comm]

private theorem matrix_eq_lem_1364 (b : ℕ → k) (n : ℕ) : polyDef_42 b (X ^ n) = b n := by
  simpa using core_arithmetic_eq_lem_5102 b 1 n

private def matrixDef_450 (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def IsDegSumLtPred {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem coeff_deg_lt_lem_2 {D : ℕ} (v : Fin D → k) : (IsDegSumLtPred v).degree < D :=
  degree_sum_fin_lt v

private theorem coeff_eq_lem_862 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (IsDegSumLtPred v).coeff i = v i := by
  classical
  simp only [IsDegSumLtPred, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem coeff_eq_of_deg_lem_4 {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    IsDegSumLtPred (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeff_eq_lem_862 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (coeff_deg_lt_lem_2 _) (by exact_mod_cast not_lt.mp hn))

private theorem core_arithmetic_eq_lem_4680 (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (matrixDef_450 b D).mulVec v j = polyDef_42 b (IsDegSumLtPred v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, matrixDef_450, Matrix.of_apply, IsDegSumLtPred, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, core_arithmetic_eq_lem_5102]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem deg_ne_zero_of_det_lem {b : ℕ → k} {D : ℕ} (h : (matrixDef_450 b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polyDef_42 b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨IsDegSumLtPred w, fun h0 => hw0 ?_, coeff_deg_lt_lem_2 w, fun j hj => ?_⟩
  · funext i
    simpa [coeff_eq_lem_862] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [core_arithmetic_eq_lem_4680] at this

private theorem core_arithmetic_eq_zero_of_det_deg_lem {b : ℕ → k} {m : ℕ} (h : (matrixDef_450 b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, polyDef_42 b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← coeff_eq_of_deg_lem_4 hr, h0]
    simp [IsDegSumLtPred]
  · funext j
    rw [core_arithmetic_eq_lem_4680, coeff_eq_of_deg_lem_4 hr]
    exact hz j j.2

private theorem mvpoly_poly_coeff_eq_zero_lem_16 {b : ℕ → k} {m : ℕ} (h : (matrixDef_450 b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, polyDef_42 b (g * X ^ j) = 0 := by
  classical
  set H := matrixDef_450 b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + IsDegSumLtPred (H⁻¹.mulVec w), monic_X_pow_add (coeff_deg_lt_lem_2 _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact coeff_deg_lt_lem_2 _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [core_arithmetic_eq_lem_4680] at this
    rw [add_mul, map_add, this, ← pow_add, matrix_eq_lem_1364]
    simp [w]

private theorem core_arithmetic_eq_zero_of_nat_deg_lem (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem nat_deg_eq_lem_46 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem core_arithmetic_eq_zero_of_deg_nat_deg_lem {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, polyDef_42 b (r * X ^ j) = 0) → r = 0)
    (h_step_hyp_33510 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polyDef_42 b (v * X ^ j) = 0)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < m, polyDef_42 b (g * X ^ j) = 0) : ∀ j < N, polyDef_42 b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have coeff_ne_zero_of_val_lem : ∃ j, j < N ∧ polyDef_42 b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find coeff_ne_zero_of_val_lem
  have h_dvd_hyp_62 : p < N := (Nat.find_spec coeff_ne_zero_of_val_lem).1
  have hp : polyDef_42 b (g * X ^ p) ≠ 0 := (Nat.find_spec coeff_ne_zero_of_val_lem).2
  have hbelow : ∀ n < p, polyDef_42 b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min coeff_ne_zero_of_val_lem hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (polynomial_rings_le_of_mvpoly_poly_lem_152 p (not_le.mp hlt))
  obtain ⟨v, abs_sum_le_lem_246, h_ideal_eq_hyp_44, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_33510 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (polyDef_42 b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = polyDef_42 b (g * h) := fun h => rfl
  have h_step_hyp_46422 : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have h_tot_deg_le_hyp_40 : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt abs_sum_le_lem_246).mpr (by exact_mod_cast h_ideal_eq_hyp_44))
  have h_step_hyp_53428 : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := core_arithmetic_eq_lem_15176 j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine core_arithmetic_eq_zero_of_nat_deg_lem ψ _ fun n hn => h_step_hyp_46422 n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← h_step_hyp_53428, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have polynomial_rings_eq_lem_1442 : v /ₘ g ≠ 0 := by
    intro h0
    apply abs_sum_le_lem_246
    rw [← h_step_hyp_53428, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have IsPolyCoeffNatDegLePred6 : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) polynomial_rings_eq_lem_1442]
    omega
  have h1 := core_arithmetic_eq_lem_15176 (p - s) (by omega)
  rw [← h_step_hyp_53428, hr, zero_add, mul_assoc, ← hψ,
    nat_deg_eq_lem_46 ψ _ fun n hn => h_step_hyp_46422 n (IsPolyCoeffNatDegLePred6 ▸ hn), IsPolyCoeffNatDegLePred6, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr polynomial_rings_eq_lem_1442) hp h1

private theorem coeff_nat_deg_sum_mem_lem_22 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    polyDef_42 b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, core_arithmetic_eq_lem_5102]

private theorem coeff_nat_deg_eq_lem_52 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      polyDef_42 b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_nat_deg_sum_mem_lem_22]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem core_arithmetic_eq_lem_5222 : PolyMatrixDetStruct2 := by
  intro k _ f D₀ D₁ hD diff_det_eq_of_matrix_lem_6
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (matrixDef_450 b D).det ≠ 0) D₀
  have hm : (matrixDef_450 b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (matrixDef_450 b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have h_le_hyp_6494 : m ≤ D₀ := Nat.findGreatest_le D₀
  have h_step_hyp_33510 : ∀ D, m < D → D ≤ D₁ → (matrixDef_450 b D).det = 0 := fun D hD' h_le_hyp_11480 => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact diff_det_eq_of_matrix_lem_6 D (by omega) h_le_hyp_11480
  obtain ⟨g, hg, hgm, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := mvpoly_poly_coeff_eq_zero_lem_16 hm
  have core_arithmetic_eq_lem_7230 := core_arithmetic_eq_zero_of_deg_nat_deg_lem hg hgm (fun r hr hz => core_arithmetic_eq_zero_of_det_deg_lem hm hr hz)
    (fun D hD' h_le_hyp_11480 => deg_ne_zero_of_det_lem (h_step_hyp_33510 D hD' h_le_hyp_11480)) polynomial_rings_le_of_mvpoly_poly_lem_152
  set B := PowerSeries.mk b
  set Q := g.reverse
  have h_step_hyp_24324 : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have artin_galois_eq_lem_782 : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases val_fld_2864 : T = 0
    · exact Or.inr val_fld_2864
    · left
      exact (natDegree_lt_iff_degree_lt val_fld_2864).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at artin_galois_eq_lem_782 ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, h_step_hyp_24324.trans h_le_hyp_6494, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (h_step_hyp_24324.trans h_le_hyp_6494)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [artin_galois_eq_lem_782]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, coeff_nat_deg_eq_lem_52, core_arithmetic_eq_lem_7230 j (by omega), sub_zero]

end Corollaries.Curves
