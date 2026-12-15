import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202Part2
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514Part2
import Proofs.WittSubspace.CombinatoricsGraphNs430Sum186
import Proofs.WittSubspace.WittSubspaceNs66DefsPoly94

noncomputable section
open scoped ENNReal

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950

private theorem core_arithmetic_prop_lem_3846 (p : ℕ) {s m l y t : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (artin_galois_eq_lem_3756 : y + 4 ≤ l) (i : Fin s) :
    2 ^ t * sumDef_180 p (m := m) x
        (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ m < l * p ^ m) ≤
      2 ^ (t * (l - y - 3)) *
        ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + t * wittSubspaceDef_192 p i v) b := by
  obtain ⟨k, rfl⟩ : ∃ k, l = y + 4 + k := ⟨l - (y + 4), by omega⟩
  unfold sumDef_180
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + t * wittSubspaceDef_192 p i v) b =
        Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * Finsupp.weight (wittSubspaceDef_192 p i) b := by
      simp only [sum_eq_lem_38, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    have hd : Finsupp.weight (wittSubspaceDef_192 p i) b ≤ k * p ^ m := by
      have : Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ m < (y + 4) * p ^ m + k * p ^ m := by
        rw [← add_mul]; exact h
      omega
    have matrix_linear_eq_lem_5150 : y + 4 + k - y - 3 = k + 1 := by omega
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (1 : ℝ≥0∞) ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (wittSubspaceDef_192 p i) b) := by
      calc (1 : ℝ≥0∞) = 2 ^ (t * k) * x ^ (t * (k * p ^ m)) := by
            rw [show t * (k * p ^ m) = p ^ m * (t * k) by ring, pow_mul x, hx, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (wittSubspaceDef_192 p i) b) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one zero_le hx1 (Nat.mul_le_mul_left t hd)) zero_le
    rw [hw, pow_add, matrix_linear_eq_lem_5150, mul_add, mul_one, pow_add]
    calc (2 : ℝ≥0∞) ^ t * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b
        = 2 ^ t * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b * 1 := by rw [mul_one]
      _ ≤ 2 ^ t * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b *
            (2 ^ (t * k) * x ^ (t * Finsupp.weight (wittSubspaceDef_192 p i) b)) := by gcongr
      _ = 2 ^ (t * k) * 2 ^ t *
            (x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b * x ^ (t * Finsupp.weight (wittSubspaceDef_192 p i) b)) := by ring
  · simp

private theorem prod_mem_lem_190 (t n : ℕ) :
    t.factorial * ∏ j ∈ Finset.range n, (j + 1 + t) = (n + t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show n + 1 + t = n + t + 1 by ring,
      Nat.factorial_succ (n + t)]
    ring

private theorem core_arithmetic_prop_of_prime_sum_lem (p : ℕ) [Fact p.Prime] {s n t : ℕ} (hnp : n + t ≤ p)
    {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ (n + 1) = 2⁻¹) (i : Fin s) :
    ((n + t).factorial : ℝ≥0∞) *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + t * wittSubspaceDef_192 p i v) b ≤
      4 * (t.factorial : ℝ≥0∞) * n.factorial *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  rw [prod_eq_of_sum_lem_26, prod_eq_of_sum_lem_26]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (wittMvpolyPolyDef_78 p v + t * wittSubspaceDef_192 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : wittSubspaceDef_192 p i v = p ^ ((v.2 : ℕ) + 1) := ite_eq_left h.1
      have hW : wittMvpolyPolyDef_78 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos (by omega) _
      have hg := WittJetPolynomials.polynomial_rings_le_lem_1228 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (by omega) hq)
      rw [ite_eq_left h, ite_eq_left h, hD, hW,
        show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + t * p ^ ((v.2 : ℕ) + 1) =
          ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
      have matrix_linear_exists_lem_288 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 matrix_linear_exists_lem_288]
      convert hg using 1 <;> ring
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  set E := ∑ j ∈ Finset.range n, (j + 1 + t) * p ^ (j + 1) with h_step_hyp_46612
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞) * x ^ E := by
    rw [prod_lt_lem_22 i (fun j => ((j + 1 + t : ℕ) : ℝ≥0∞) * x ^ ((j + 1 + t) * p ^ (j + 1)))]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prod_lt_lem_22 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have mvpoly_poly_tot_deg_le_lem_206 := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at mvpoly_poly_tot_deg_le_lem_206
  have hE : E ≤ 2 * p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + t) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + t) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + t) * (2 * p ^ n) := Nat.mul_le_mul_left _ (prime_abs_sum_le_lem_4 hp n)
      _ ≤ p * (2 * p ^ n) := Nat.mul_le_mul_right _ hnp
      _ = 2 * p ^ (n + 1) := by ring
  have hXE : (4⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    calc (4⁻¹ : ℝ≥0∞) = x ^ (2 * p ^ (n + 1)) := by
          rw [mul_comm, pow_mul, hx, ← ENNReal.inv_pow]; norm_num
      _ ≤ x ^ E := pow_le_pow_of_le_one zero_le hx1.le hE
  set G := ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + t * wittSubspaceDef_192 p i v))⁻¹
  set P := ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞)
  have hfac : ((n + t).factorial : ℝ≥0∞) = t.factorial * P := by
    rw [← prod_mem_lem_190 t n, Nat.cast_mul]
  calc ((n + t).factorial : ℝ≥0∞) * G = t.factorial * (4 * (4⁻¹ * (P * G))) := by
        rw [hfac, ← mul_assoc 4, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
          mul_assoc]
    _ ≤ t.factorial * (4 * (x ^ E * (P * G))) := by gcongr
    _ = 4 * t.factorial * (P * x ^ E * G) := by ring
    _ ≤ 4 * t.factorial * (n.factorial * ∏ v : Fin s × Fin (n + 1), (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹) := by
        gcongr
    _ = _ := by ring

private theorem core_arithmetic_le_lem_1322 {n l y : ℕ} (hn : n + 1 = 2 ^ l) (artin_galois_eq_lem_3756 : y + 4 ≤ l) :
    2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤ 4 * (n + 2 ^ y).factorial := by
  have h1 : (2 ^ y).factorial ≤ 2 ^ (2 ^ y * y) := by
    calc (2 ^ y).factorial ≤ (2 ^ y) ^ 2 ^ y := Nat.factorial_le_pow _
      _ = 2 ^ (2 ^ y * y) := by rw [← pow_mul, mul_comm]
  have h2 : n.factorial * 2 ^ (2 ^ y * l) ≤ (n + 2 ^ y).factorial := by
    calc n.factorial * 2 ^ (2 ^ y * l) = n.factorial * (n + 1) ^ 2 ^ y := by
          rw [hn, ← pow_mul, mul_comm l]
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have h3 : 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) ≤ 2 ^ (2 ^ y * l) := by
    rw [← pow_add, ← mul_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc 2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial
      ≤ 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) * n.factorial := by gcongr
    _ ≤ 2 ^ (2 ^ y * l) * n.factorial := by gcongr
    _ = n.factorial * 2 ^ (2 ^ y * l) := mul_comm _ _
    _ ≤ (n + 2 ^ y).factorial := h2
    _ ≤ 4 * (n + 2 ^ y).factorial := by omega

theorem abs_eq_lem_44 : IsPrimeLePred66 := by
  unfold IsPrimeLePred66
  intro p _ s l x hp _ hx1 hx i y
  rcases Nat.lt_or_ge l (y + 4) with artin_galois_eq_lem_3756 | artin_galois_eq_lem_3756
  · have h0 : sumDef_180 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) = 0 := by
      unfold sumDef_180
      refine ENNReal.tsum_eq_zero.2 fun b => ite_eq_right fun h => ?_
      have : l * p ^ 2 ^ l ≤ (y + 4) * p ^ 2 ^ l := Nat.mul_le_mul_right _ artin_galois_eq_lem_3756.le
      omega
    rw [h0, mul_zero]
    exact zero_le
  have IsConvexMeasureExistsPred82 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
    simp [sumDef_180]
  rw [IsConvexMeasureExistsPred82]
  have h1 := core_arithmetic_prop_lem_3846 p (t := 2 ^ y) hx1.le hx artin_galois_eq_lem_3756 i
  refine h1.trans ?_
  have h_step_hyp_2294 : 2 ^ y ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 :=
    ⟨2 ^ l - 1, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos l)).symm⟩
  rw [hn] at hx hp h_step_hyp_2294 ⊢
  have h2 := core_arithmetic_prop_of_prime_sum_lem p (t := 2 ^ y) (by omega) hx1 hx i
  have h3 := core_arithmetic_le_lem_1322 hn.symm artin_galois_eq_lem_3756
  have h_eq_hyp_9622 : (2 : ℝ≥0∞) ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤
      4 * ((n + 2 ^ y).factorial : ℝ≥0∞) := by exact_mod_cast h3
  have hF0 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h_has_deriv_hyp_4 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hF0 h_has_deriv_hyp_4]
  set G := ∑' b : Fin s × Fin (n + 1) →₀ ℕ,
    x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + 2 ^ y * wittSubspaceDef_192 p i v) b
  set Z := ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b
  calc ((n + 2 ^ y).factorial : ℝ≥0∞) * (2 ^ (2 ^ y * (l - y - 3)) * G)
      = 2 ^ (2 ^ y * (l - y - 3)) * (((n + 2 ^ y).factorial : ℝ≥0∞) * G) := by ring
    _ ≤ 2 ^ (2 ^ y * (l - y - 3)) * (4 * (2 ^ y).factorial * n.factorial * Z) := by gcongr
    _ = 4 * Z * (2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial) := by ring
    _ ≤ 4 * Z * (4 * ((n + 2 ^ y).factorial : ℝ≥0∞)) := by gcongr
    _ = ((n + 2 ^ y).factorial : ℝ≥0∞) * (16 * Z) := by ring

end Arithmetic2.V.WittSubspaceNs66

end

section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.V.WittSubspaceNs66

open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
open Classical in
private theorem sum_le_lem_352 {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    sumDef_180 p x A ≤ sumDef_180 p x B + ∑ i, sumDef_180 p x (C i) := by
  unfold sumDef_180
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]

private theorem sum_le_lem_1326 (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine combinatorics_graph_le_lem_2810 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sum_prod_eq_lem_96 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact combinatorics_graph_le_of_sum_lem_14
    _ = _ := mul_comm _ _

private theorem combinatorics_graph_prop_lem_1252 {s l : ℕ} {x Z : ℝ≥0∞}
    (mvpoly_poly_ideal_exists_lem_42 : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), sumDef_180 p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := combinatorics_graph_le_lem_2538 (mvpoly_poly_ideal_exists_lem_42 i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => combinatorics_graph_le_lem_2358 ?_ _
        refine (supp_sum_le_lem _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => card_ncard_abs_le_lem_10 _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, sumDef_180 p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => abs_le_of_sum_lem_6 p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ h_step_hyp_57204 : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          combinatorics_graph_le_lem_1898 (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        combinatorics_graph_le_lem_2358 (sum_le_lem_1326 s k) _
    _ = _ := by push_cast; ring

private theorem combinatorics_graph_prop_lem_864 {s l y H : ℕ} {x Z : ℝ≥0∞}
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i : Fin s, 2 ^ 2 ^ y * sumDef_180 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
        ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
            ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact card_ncard_abs_le_lem_10 _
    _ = H * (sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) * (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, abs_le_of_sum_lem_6]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (sum_le_lem_352 p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (wittSubspaceDef_192 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => combinatorics_graph_le_lem_2538 (polynomial_rings_le_of_mvpoly_poly_lem_152 i))
        simp [sumDef_180]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem combinatorics_graph_prop_lem_1014 {s l : ℕ} {x Z : ℝ≥0∞}
    (IsConvexMeasureExistsPred82 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (h_eq_hyp_2662 : Z ≠ ⊤)
    (mvpoly_poly_ideal_exists_lem_42 : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
        ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have matrix_eq_zero_lem_168 : 2⁻¹ * Z ≤ sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := sum_le_lem_352 p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [IsConvexMeasureExistsPred82] at h1
    have h2 : ∑ i : Fin s, sumDef_180 p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤ 2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := combinatorics_graph_le_lem_2538 (mvpoly_poly_ideal_exists_lem_42 i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            combinatorics_graph_le_lem_1898
              (combinatorics_graph_le_lem_2982 (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_eq_hyp_2662) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 - x)⁻¹ :=
        combinatorics_graph_le_lem_1898 matrix_eq_zero_lem_168 _
    _ = ∑' w, x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
          ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (abs_le_of_sum_lem_6 p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        rw [ncard_eq_lem_14 ((card_ncard_abs_le_lem_4 p w).subset fun b hb => hb.1)]

private theorem sum_le_lem_1042 {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC

private theorem combinatorics_graph_le_lem_634 (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem combinatorics_graph_eq_lem_5704 : IsPrimeEqPred84 := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, h_step_hyp_16180, h_diff_hyp, h_step_hyp_29724, htail⟩ := hM p s l hl
  have mvpoly_poly_ideal_exists_lem_42 := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := fun i : Fin s => hD p s l x hl hx0 hx1 h_step_hyp_16180 i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have h_step_hyp_20744 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_diff_hyp (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have h_step_hyp_55234 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_step_hyp_29724 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine combinatorics_graph_exists_of_sum_lem_12 (x := x)
    (Q := sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ h_step_hyp_20744 h_step_hyp_55234 ?_ ?_ ?_
  · refine (sum_le_lem_1042 (combinatorics_graph_prop_lem_1252 p mvpoly_poly_ideal_exists_lem_42 (5 * s + 5)) (combinatorics_graph_prop_lem_864 p (H := H) polynomial_rings_le_of_mvpoly_poly_lem_152)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      combinatorics_graph_le_lem_2982 (combinatorics_graph_le_lem_634 s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine combinatorics_graph_le_lem_2982 ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          add_le_add (combinatorics_graph_le_lem_1898 c1 _) (combinatorics_graph_le_lem_1898 c2 _)
      _ = _ := by push_cast; ring
  · refine combinatorics_graph_prop_lem_1014 p rfl h_step_hyp_29724 mvpoly_poly_ideal_exists_lem_42 (5 * s + 5) ?_
    have det_eq_lem_132 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := combinatorics_graph_le_lem_328 h1
    omega

end Arithmetic2.V.WittSubspaceNs66

end

end

section

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped Pointwise

theorem witt_subspace_eq_lem_2078 : IsMvpolyPolyPrimeLePred24 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (ConvexMeasureNs106 fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold mvpolyPolyDef_234 at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨h_step_hyp_1558, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b) • w (polyDef_94 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (mvpolyPolyDef_342 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have core_arithmetic_exists_lem_718 := hM1 (mem_support_iff.mp h2)
  have h_le_hyp_7358 := hM2 (mem_support_iff.mp h3)
  have det_eq_lem_132 : (∑ i, (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b) • w (polyDef_94 m (e.symm i))) =
      D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b) • w (polyDef_94 m (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (wittSubspaceDef_192 p i) b else 0 := by
      intro i
      simp only [w, polyDef_94, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_le_hyp_13608 : (∑ v ∈ b.support, b v • w (mvpolyPolyDef_342 m (e.symm v.1, v.2))) =
      Finsupp.weight (wittSubspaceDef_192 p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, mvpolyPolyDef_342, wittSubspaceDef_192, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => polyDef_94 m (e.symm i)) (by
      intro i j hij
      simpa [polyDef_94] using congrArg (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => polyDef_94 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold IsWittMvpolyPolyLePred30 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (polyDef_94 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, polyDef_94, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, core_arithmetic_exists_lem_718, h_le_hyp_7358, det_eq_lem_132, h_le_hyp_13608]
  rw [add_mul, one_mul]
  omega

end Arithmetic2.V.WittSubspaceNs66

end
