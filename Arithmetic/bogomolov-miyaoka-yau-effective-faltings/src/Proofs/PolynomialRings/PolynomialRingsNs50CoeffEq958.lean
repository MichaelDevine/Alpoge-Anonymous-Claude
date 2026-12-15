import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.CoreArithmetic.CoreArithmeticNs1516MvpolyPolyExp
import Proofs.CoreArithmetic.CoreArithmeticNs2930SumLe1518

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open Arithmetic2.MilnorWood.Genus HahnSeries
open CoreArithmeticNs1516 CoreArithmeticNs2930


private theorem coeff_eq_lem_958 {E : Type} [Field E] (x : E⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ E (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem matrix_linear_eq_lem_318 {a b : ℕ} (hab : a.Coprime b) {m m' : Fin 2 →₀ ℕ} (hm1 : m 1 < a) (h_le_hyp_4530 : m' 1 < a)
    (ha : 0 < a) (heq : m 0 * a + m 1 * b = m' 0 * a + m' 1 * b) : m = m' := by
  have absDef_164 : m 1 * b ≡ m' 1 * b [MOD a] := by
    have h1 := congrArg (· % a) heq
    simp only [Nat.add_comm (m 0 * a), Nat.add_comm (m' 0 * a), Nat.add_mul_mod_self_right] at h1
    exact h1
  have h1 : m 1 = m' 1 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hab absDef_164) hm1 h_le_hyp_4530
  have h0 : m 0 = m' 0 := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_right ha (by omega)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem polynomial_rings_eq_lem_872 {E : Type} [Field E] (a : ℕ) :
    (single (1 : ℤ) (1 : E)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1010 {E : Type} [Field E] {a b : ℕ} {y z : E⸨X⸩} {F : MvPolynomial (Fin 2) E}
    {Y Z : PowerSeries E} (h_eq_hyp_3080 : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ E Y)
    (h_eq_hyp_194 : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ E Z) (hF : IsMvpolyPolySuppEqZeroPred a b y z F) :
    Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1 = 0 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : E) with hs
  have hY : ofPowerSeries ℤ E Y = s ^ a * y := by
    rw [h_eq_hyp_3080, ← mul_assoc, polynomial_rings_eq_lem_872, one_mul]
  have IsConvexMeasureExistsPred82 : ofPowerSeries ℤ E Z = s ^ b * z := by
    rw [h_eq_hyp_194, ← mul_assoc, polynomial_rings_eq_lem_872, one_mul]
  have hX : ofPowerSeries ℤ E PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have h_poly_hyp_84 : z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) = 0 := by
    have h0 := hF.1
    rw [hFH, map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h0
    simpa [Fin.prod_univ_two] using h0
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, map_add, map_sub, map_sum, map_pow, map_pow, hY, IsConvexMeasureExistsPred82]
  have h_abs_hyp_36 : ∀ m ∈ H.support, ofPowerSeries ℤ E (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF.2 m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, IsConvexMeasureExistsPred82, ofPowerSeries_C, matrix_linear_le_lem_1900,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum]
  calc (s ^ b * z) ^ a - (s ^ a * y) ^ b + s ^ (a * b) * ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)
      = s ^ (a * b) * (z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
        ring
    _ = 0 := by rw [h_poly_hyp_84, mul_zero]


theorem polynomial_rings_eq_lem_1520 : MvpolyPolyCoprimeStruct := by
  intro E _ _ v a b y z F B ha hb hab hy hz hF hB h_mem_hyp_1420 h_step_hyp_35344 w
  have h_eq_hyp_3080 := coeff_eq_lem_958 y (-(a : ℤ)) hy.2
  have h_eq_hyp_194 := coeff_eq_lem_958 z (-(b : ℤ)) hz.2
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with h_step_hyp_54166
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with h_step_hyp_32496
  have hrel := polynomial_rings_prop_of_mvpoly_poly_lem_1010 h_eq_hyp_3080 h_eq_hyp_194 hF
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  have h_step_hyp_45356 : ∀ k : ℕ, PowerSeries.coeff k Y = y.coeff ((k : ℤ) - a) := by
    intro k
    rw [h_step_hyp_54166, PowerSeries.coeff_mk, sub_eq_add_neg]
  have h_step_hyp_2426 : ∀ k : ℕ, PowerSeries.coeff k Z = z.coeff ((k : ℤ) - b) := by
    intro k
    rw [h_step_hyp_32496, PowerSeries.coeff_mk, sub_eq_add_neg]
  have h_mem_hyp_2608 : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_45356]
    simpa using hy.1
  have h_diff_hyp : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_2426]
    simpa using hz.1
  have hbounds : ∀ m ∈ H.support, m 0 < b ∧ m 1 < a := by
    intro m hm
    have hlt := hF.2 m hm
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> simp only [not_lt] at hc <;> nlinarith
  have hw : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) ∧ a * b - (m 0 * a + m 1 * b) ≤ a * b := by
    intro m hm
    have hlt := hF.2 m hm
    omega
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => a * b - (m 0 * a + m 1 * b)) H.support := by
    intro m hm m' hm' heq
    have hlt := hF.2 m hm
    have hlt' := hF.2 m' hm'
    exact matrix_linear_eq_lem_318 hab (hbounds m hm).2 (hbounds m' hm').2 ha (by simp only at heq; omega)
  have he : ∀ m ∈ H.support, m 0 ≤ b := fun m hm => (hbounds m hm).1.le
  have hf : ∀ m ∈ H.support, m 1 ≤ a := fun m hm => (hbounds m hm).2.le
  have h_step_hyp_56102 : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k := fun k => by rw [h_step_hyp_45356]; exact h_mem_hyp_1420 k
  have h_disjoint_hyp_40 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k := fun k hk => by rw [h_step_hyp_2426]; exact h_step_hyp_35344 k hk
  refine ⟨fun hva => ?_, fun core_arithmetic_eq_lem_15176 => ?_⟩
  · have matrix_linear_eq_lem_5150 : 4 * a + 2 * b + 6 ≤ 2 ^ (a * b + 5) := by
      obtain ⟨n, hn⟩ : ∃ n, n = a * b := ⟨_, rfl⟩
      have han : a ≤ n := hn ▸ Nat.le_mul_of_pos_right a hb
      have core_arithmetic_prop_lem_3428 : b ≤ n := hn ▸ Nat.le_mul_of_pos_left b ha
      have htwo : n < 2 ^ n := Nat.lt_two_pow_self
      rw [← hn, _root_.pow_add]
      norm_num
      omega
    rw [← h_step_hyp_2426]
    calc v (PowerSeries.coeff w Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ w :=
          core_arithmetic_prop_of_coeff_sum_lem_2 v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
            (fun m => m 1) a b Y Z B h_mem_hyp_2608 h_diff_hyp hrel hw hinj he hf hB h_step_hyp_56102 h_disjoint_hyp_40 hva w
      _ ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w := by
          gcongr
          · norm_num
  · rw [← h_step_hyp_2426]
    exact core_arithmetic_prop_of_coeff_sum_lem v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
      (fun m => m 1) a b Y Z B h_mem_hyp_2608 h_diff_hyp hrel hw hinj hB h_step_hyp_56102 h_disjoint_hyp_40 core_arithmetic_eq_lem_15176 (Nat.cast_ne_zero.mpr ha.ne') w

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
