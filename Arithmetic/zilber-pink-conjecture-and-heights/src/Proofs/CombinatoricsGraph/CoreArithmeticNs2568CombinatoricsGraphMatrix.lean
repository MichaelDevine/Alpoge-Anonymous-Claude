import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false

namespace PureShimura.CoreArithmeticNs2568
open Matrix

theorem combinatorics_graph_prop_of_matrix_lem_6 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : MatrixLinearNs2280 v r A) (hr : r ≤ r') : MatrixLinearNs2280 v r' A := fun i j => (h i j).trans hr

theorem norm_le_of_prime_lem_16 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_1682)).trans h2

theorem combinatorics_graph_le_of_prime_abs_lem {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) r ≤ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, combinatorics_graph_prop_of_matrix_lem_6 a2 h⟩, ⟨mvpoly_poly_eq_lem_1986, combinatorics_graph_prop_of_matrix_lem_6 polynomial_rings_eq_lem_4406 h⟩⟩⟩

theorem abs_prop_of_prime_lem_4 {n l : ℕ} [Fact l.Prime] (m : ℕ) (r : ℝ) (k t : GL (Fin n) ℚ_[l])
    (hk : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |r| (k.1 - 1)) (ht : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ m) t) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ m * |r| * (l : ℝ) ^ m) ((t⁻¹ * k * t).1 - 1) := by
  have e : (t⁻¹ * k * t).1 - 1 = (t⁻¹).1 * (k.1 - 1) * t.1 := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
  rw [e]
  exact (ht.2.mul hk (by positivity) (abs_nonneg r)).mul ht.1 (by positivity) (by positivity)

theorem combinatorics_graph_mem_of_prime_lem_2 {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m)
    (k t : GL (Fin n) ℚ_[l]) (hk : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (3 * m))⁻¹) (h_le_hyp_7066 : t ∈ G L ℚ_[l])
    (ht : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ m) t) : t⁻¹ * k * t ∈ PolynomialRingsNs1298 L l := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have val : (l : ℝ) ^ m * |((l : ℝ) ^ (3 * m))⁻¹| * (l : ℝ) ^ m = ((l : ℝ) ^ m)⁻¹ := by
    rw [abs_of_nonneg (by positivity), show 3 * m = m + m + m by ring, pow_add, pow_add]
    have : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    field_simp
  have base : ∀ k' ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (3 * m))⁻¹,
      MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (t⁻¹ * k' * t).1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) := by
    intro k' hk'
    obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hk'
    obtain ⟨⟨_, a2⟩, _⟩ := (Submonoid.mem_units_iff _ _).1 hu
    have b := abs_prop_of_prime_lem_4 m _ k' t a2 ht
    rw [val] at b
    have b' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) :=
      combinatorics_graph_prop_of_matrix_lem_6 b (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_le_of_prime_lem_16 m h3)
    refine ⟨?_, b'⟩
    have : (t⁻¹ * k' * t).1 = 1 + ((t⁻¹ * k' * t).1 - 1) := by abel
    rw [this]
    exact MatrixLinearNs2280.add mvpoly_poly_matrix_le_lem_16 (combinatorics_graph_prop_of_matrix_lem_6 b (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_1682)))
  have h_step_hyp_642 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hk).1
  refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem h_le_hyp_7066) h_step_hyp_642) h_le_hyp_7066,
    (Submonoid.mem_units_iff _ _).2 ⟨base k hk, ?_⟩⟩
  rw [show (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t by group]
  exact base k⁻¹ ((IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).inv_mem hk)

theorem combinatorics_graph_lt_lem_198 : IsIdealPrimeValExistsPred := by
  intro n L l _ δ w t e m ht hb h3
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have h_le_hyp_7066 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 ht).1
  have core_arithmetic_le_lem_4728 : ((l : ℝ) ^ (3 * m))⁻¹ ≤ ((l : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_1682 (by omega))
  have a3 : |((l : ℝ) ^ (3 * m))⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact core_arithmetic_le_lem_4728.trans (norm_le_of_prime_lem_16 m h3)
  have a1 : |((l : ℝ) ^ m)⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact norm_le_of_prime_lem_16 m h3
  refine ⟨⟨le_rfl, combinatorics_graph_le_of_prime_abs_lem L a3, combinatorics_graph_le_of_prime_abs_lem L a1, h_le_hyp_7066, hb⟩, ?_, ?_⟩
  · refine ⟨{(QuotientGroup.mk (1 : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ PolynomialRingsNs1298 L l)}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro k hk o ho
      rw [Finset.mem_singleton] at ho ⊢
      subst ho
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (PolynomialRingsNs1298 L l).inv_mem (Subgroup.mem_inf.1 hk).1
    · intro k hk
      have c := combinatorics_graph_mem_of_prime_lem_2 L m h3 k t hk h_le_hyp_7066 hb
      refine ⟨t, ht, ?_, 1, (IsSubmoduleAbsExistsPred80 L ℚ_[l]).one_mem, by simpa using c⟩
      rw [Finset.mem_singleton, QuotientGroup.eq]
      simpa using (PolynomialRingsNs1298 L l).inv_mem c
  · refine ⟨{1}, Finset.card_singleton _, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).one_mem, ⟨1, (IsSubmoduleAbsExistsPred80 L ℚ_[l]).one_mem, by simp⟩, ?_⟩
    intro k' hk' _ _ _ _
    rw [Finset.mem_singleton] at hk'
    exact hk'.symm

end PureShimura.CoreArithmeticNs2568
