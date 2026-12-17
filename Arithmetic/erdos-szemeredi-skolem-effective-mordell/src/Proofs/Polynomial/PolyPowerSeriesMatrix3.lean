module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

open Polynomial

variable {k : Type} [Field k]

private def polyLinearMapDef_3 (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem aux_eq_lem_3420 (b : ℕ → k) (c : k) (n : ℕ) :
    polyLinearMapDef_3 b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [polyLinearMapDef_3, mul_comm]

private theorem aux_eq_lem_7366 (b : ℕ → k) (n : ℕ) : polyLinearMapDef_3 b (X ^ n) = b n := by
  simpa using aux_eq_lem_3420 b 1 n

private def matrixDef_171 (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def polySumDef_12 {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem aux_lt_lem_203 {D : ℕ} (v : Fin D → k) : (polySumDef_12 v).degree < D :=
  degree_sum_fin_lt v

private theorem coeff_eq_lem_169 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (polySumDef_12 v).coeff i = v i := by
  classical
  simp only [polySumDef_12, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem coeff_eq_of_poly_lem_27 {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    polySumDef_12 (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeff_eq_lem_169 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (aux_lt_lem_203 _) (by exact_mod_cast not_lt.mp hn))

private theorem matrix_eq_lem_68 (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (matrixDef_171 b D).mulVec v j = polyLinearMapDef_3 b (polySumDef_12 v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, matrixDef_171, Matrix.of_apply, polySumDef_12, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, aux_eq_lem_3420]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem poly_ne_zero_of_det_lem {b : ℕ → k} {D : ℕ} (h : (matrixDef_171 b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polyLinearMapDef_3 b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨polySumDef_12 w, fun h0 => hw0 ?_, aux_lt_lem_203 w, fun j hj => ?_⟩
  · funext i
    simpa [coeff_eq_lem_169] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [matrix_eq_lem_68] at this

private theorem eq_zero_of_det_lem_5 {b : ℕ → k} {m : ℕ} (h : (matrixDef_171 b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, polyLinearMapDef_3 b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← coeff_eq_of_poly_lem_27 hr, h0]
    simp [polySumDef_12]
  · funext j
    rw [matrix_eq_lem_68, coeff_eq_of_poly_lem_27 hr]
    exact hz j j.2

private theorem aux_lem_5575 {b : ℕ → k} {m : ℕ} (h : (matrixDef_171 b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, polyLinearMapDef_3 b (g * X ^ j) = 0 := by
  classical
  set H := matrixDef_171 b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + polySumDef_12 (H⁻¹.mulVec w), monic_X_pow_add (aux_lt_lem_203 _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact aux_lt_lem_203 _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [matrix_eq_lem_68] at this
    rw [add_mul, map_add, this, ← pow_add, aux_eq_lem_7366]
    simp [w]

private theorem aux_eq_zero_lem_543 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem poly_eq_of_linear_map_lem (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem eq_zero_of_poly_lem_2 {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, polyLinearMapDef_3 b (r * X ^ j) = 0) → r = 0)
    (h_step_29503 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, polyLinearMapDef_3 b (v * X ^ j) = 0)
    (aux_sym_8976 : ∀ j < m, polyLinearMapDef_3 b (g * X ^ j) = 0) : ∀ j < N, polyLinearMapDef_3 b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have aux_sym_8036 : ∃ j, j < N ∧ polyLinearMapDef_3 b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find aux_sym_8036
  have h_step_13302 : p < N := (Nat.find_spec aux_sym_8036).1
  have hp : polyLinearMapDef_3 b (g * X ^ p) ≠ 0 := (Nat.find_spec aux_sym_8036).2
  have hbelow : ∀ n < p, polyLinearMapDef_3 b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min aux_sym_8036 hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (aux_sym_8976 p (not_le.mp hlt))
  obtain ⟨v, aux_sym_10642, h_step_50115, aux_sym_6589⟩ := h_step_29503 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (polyLinearMapDef_3 b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = polyLinearMapDef_3 b (g * h) := fun h => rfl
  have h_step_41002 : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have h_step_27891 : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt aux_sym_10642).mpr (by exact_mod_cast h_step_50115))
  have h_step_47308 : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := aux_sym_6589 j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine aux_eq_zero_lem_543 ψ _ fun n hn => h_step_41002 n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← h_step_47308, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have aux_sym_2439 : v /ₘ g ≠ 0 := by
    intro h0
    apply aux_sym_10642
    rw [← h_step_47308, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have aux_sym_8921 : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) aux_sym_2439]
    omega
  have h1 := aux_sym_6589 (p - s) (by omega)
  rw [← h_step_47308, hr, zero_add, mul_assoc, ← hψ,
    poly_eq_of_linear_map_lem ψ _ fun n hn => h_step_41002 n (aux_sym_8921 ▸ hn), aux_sym_8921, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr aux_sym_2439) hp h1

private theorem poly_finset_eq_lem_10 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    polyLinearMapDef_3 b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, aux_eq_lem_3420]

private theorem poly_power_series_lem_7 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      polyLinearMapDef_3 b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, poly_finset_eq_lem_10]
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

theorem aux_lem_6789 : polyPowerSeriesMatrixDef_4 := by
  intro k _ f D₀ D₁ hD aux_sym_6395
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (matrixDef_171 b D).det ≠ 0) D₀
  have hm : (matrixDef_171 b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (matrixDef_171 b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have h_step_23288 : m ≤ D₀ := Nat.findGreatest_le D₀
  have h_step_29503 : ∀ D, m < D → D ≤ D₁ → (matrixDef_171 b D).det = 0 := fun D hD' h_step_41229 => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact aux_sym_6395 D (by omega) h_step_41229
  obtain ⟨g, hg, hgm, aux_sym_8976⟩ := aux_lem_5575 hm
  have aux_sym_3246 := eq_zero_of_poly_lem_2 hg hgm (fun r hr hz => eq_zero_of_det_lem_5 hm hr hz)
    (fun D hD' h_step_41229 => poly_ne_zero_of_det_lem (h_step_29503 D hD' h_step_41229)) aux_sym_8976
  set B := PowerSeries.mk b
  set Q := g.reverse
  have h_step_21559 : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have aux_sym_1068 : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases aux_sym_4786 : T = 0
    · exact Or.inr aux_sym_4786
    · left
      exact (natDegree_lt_iff_degree_lt aux_sym_4786).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at aux_sym_1068 ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, h_step_21559.trans h_step_23288, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (h_step_21559.trans h_step_23288)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [aux_sym_1068]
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
        rw [← hgm, poly_power_series_lem_7, aux_sym_3246 j (by omega), sub_zero]

end AuxNs3019.AuxNs6255
