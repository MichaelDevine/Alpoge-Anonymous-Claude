module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
namespace CoreArithmeticNs106

open Finset

variable {ι : Type*} [DecidableEq ι]

def sumProdDef_12 (x : ι → ℝ) (S : Finset ι) (N : ℕ) : ℝ :=
  ∑ i ∈ S, x i ^ N / ∏ j ∈ S.erase i, (x i - x j)

theorem combinatorics_graph_eq_lem_472 (x : ι → ℝ) (S : Finset ι) (hx : Set.InjOn x S) {a : ι} (ha : a ∈ S) (N : ℕ) :
    sumProdDef_12 x S (N + 1) = x a * sumProdDef_12 x S N + sumProdDef_12 x (S.erase a) N := by
  have key : ∀ i ∈ S.erase a, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) =
      x i ^ N / ∏ j ∈ (S.erase a).erase i, (x i - x j) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have haS : a ∈ S.erase i := Finset.mem_erase.2 ⟨hia.symm, ha⟩
    have coeff_ne_zero_of_val_lem : x i - x a ≠ 0 := sub_ne_zero.2 fun h => hia (hx hiS ha h)
    rw [← Finset.mul_prod_erase (S.erase i) (fun j => x i - x j) haS, Finset.erase_right_comm,
      mul_div_mul_left _ _ coeff_ne_zero_of_val_lem]
  have h1 : sumProdDef_12 x S (N + 1) - x a * sumProdDef_12 x S N =
      ∑ i ∈ S, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) := by
    unfold sumProdDef_12
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Finset.add_sum_erase S _ ha, sub_self, zero_mul, zero_div, zero_add,
    Finset.sum_congr rfl key] at h1
  unfold sumProdDef_12 at h1 ⊢
  linarith

theorem card_eq_zero_lem_12 (x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k + 1 → Set.InjOn x S →
    (∀ N < k, sumProdDef_12 x S N = 0) ∧ sumProdDef_12 x S k = 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    refine ⟨fun N hN => absurd hN (Nat.not_lt_zero N), ?_⟩
    simp [sumProdDef_12]
  | succ k ih =>
    intro S hS hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    have hca : (S.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    have hcb : (S.erase b).card = k + 1 := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨ha0, polynomial_rings_lt_lem_106⟩ := ih (S.erase a) hca (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    obtain ⟨polynomial_rings_eq_lem_496, hb1⟩ := ih (S.erase b) hcb (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    have coeff_ne_zero_of_val_lem : x a - x b ≠ 0 := sub_ne_zero.2 fun h => hab (hx ha hb h)
    have low : ∀ N < k + 1, sumProdDef_12 x S N = 0 := by
      intro N hN
      have e1 := combinatorics_graph_eq_lem_472 x S hx ha N
      have e2 := combinatorics_graph_eq_lem_472 x S hx hb N
      have h_step_hyp_50286 : sumProdDef_12 x (S.erase a) N = sumProdDef_12 x (S.erase b) N := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | h
        · rw [ha0 N h, polynomial_rings_eq_lem_496 N h]
        · rw [h, polynomial_rings_lt_lem_106, hb1]
      have : (x a - x b) * sumProdDef_12 x S N = 0 := by rw [sub_mul]; linarith
      exact (mul_eq_zero.1 this).resolve_left coeff_ne_zero_of_val_lem
    refine ⟨low, ?_⟩
    rw [combinatorics_graph_eq_lem_472 x S hx ha k, low k (Nat.lt_succ_self k), polynomial_rings_lt_lem_106, mul_zero, zero_add]

theorem card_le_lem_1136 (x : ι → ℝ) {a b : ℝ} (ha : 0 < a) : ∀ (k d : ℕ) (S : Finset ι),
    S.card = k + 1 →
    Set.InjOn x S → (∀ i ∈ S, a ≤ x i ∧ x i ≤ b) →
      a ^ d ≤ sumProdDef_12 x S (k + d) ∧ sumProdDef_12 x S (k + d) ≤ ((k : ℝ) + 1) ^ d * b ^ d := by
  intro k
  induction k with
  | zero =>
    intro d S hS _ hab
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    have hi := hab i (Finset.mem_singleton_self i)
    simp only [sumProdDef_12, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, div_one,
        zero_add,
      Nat.cast_zero, one_pow, one_mul]
    exact ⟨pow_le_pow_left₀ ha.le hi.1 d, pow_le_pow_left₀ (ha.le.trans hi.1) hi.2 d⟩
  | succ k ih =>
    intro d
    induction d with
    | zero =>
      intro S hS hx _
      simp [(card_eq_zero_lem_12 x (k + 1) S hS hx).2]
    | succ d h_step_hyp_6462 =>
      intro S hS hx hab
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hci : (S.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi]; omega
      have e1 := combinatorics_graph_eq_lem_472 x S hx hi (k + 1 + d)
      rw [show k + 1 + (d + 1) = k + 1 + d + 1 by omega, e1]
      obtain ⟨l1, u1⟩ := h_step_hyp_6462 S hS hx hab
      obtain ⟨sqrtNormIntegralDef, core_arithmetic_eq_lem_20322⟩ := ih (d + 1) (S.erase i) hci
        (hx.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
        (fun j hj => hab j (Finset.mem_of_mem_erase hj))
      rw [show k + (d + 1) = k + 1 + d by omega] at sqrtNormIntegralDef core_arithmetic_eq_lem_20322
      have hxi := hab i hi
      have hb : 0 ≤ b := ha.le.trans (hxi.1.trans hxi.2)
      have matrix_det_le_of_cont_lem : 0 ≤ a ^ d := pow_nonneg ha.le d
      have supp_coeff_le_of_mvpoly_poly_lem_80 : 0 ≤ b ^ d := pow_nonneg hb d
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 ≤ sumProdDef_12 x S (k + 1 + d) := matrix_det_le_of_cont_lem.trans l1
      constructor
      · have : a * a ^ d ≤ x i * sumProdDef_12 x S (k + 1 + d) :=
          mul_le_mul hxi.1 l1 matrix_det_le_of_cont_lem (ha.le.trans hxi.1)
        have : 0 ≤ a * a ^ d := mul_nonneg ha.le matrix_det_le_of_cont_lem
        have : 0 ≤ a ^ (d + 1) := pow_nonneg ha.le _
        rw [pow_succ']
        nlinarith
      · have h3 : x i * sumProdDef_12 x S (k + 1 + d) ≤ b * (((k + 1 : ℕ) : ℝ) + 1) ^ d * b ^ d := by
          rw [mul_assoc]; exact mul_le_mul hxi.2 u1 hpos hb
        have h4 : ((k : ℝ) + 1) ^ (d + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
              (by linarith)
        push_cast at h3 ⊢
        have h5 : ((k : ℝ) + 1) ^ (d + 1) * b ^ (d + 1) ≤ ((k : ℝ) + 1) *
            ((k : ℝ) + 2) ^ d * b ^ (d + 1) :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hb _)
        have core_arithmetic_eq_lem_23628 : ((k : ℝ) + 1 + 1) ^ (d + 1) * b ^ (d + 1) =
            b * ((k : ℝ) + 1 + 1) ^ d * b ^ d + ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d * b ^
                (d + 1) := by
          ring
        rw [core_arithmetic_eq_lem_23628]
        linarith

def coreArithmeticDef_22 (l : ℕ) : ℝ := 1 / (l : ℝ)

theorem inj_eq_lem_146 : Function.Injective coreArithmeticDef_22 := by
  intro l l' h
  simpa [coreArithmeticDef_22] using h

theorem abs_le_lem_430 {n W l l' : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hl : l ∈ Finset.Icc n (n + W))
    (hl' : l' ∈ Finset.Icc n (n + W)) (coeff_ne_zero_of_val_lem : l ≠ l') :
    1 / (4 * (n : ℝ) ^ 2) ≤ |coreArithmeticDef_22 l - coreArithmeticDef_22 l'| := by
  rw [Finset.mem_Icc] at hl hl'
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h_le_hyp_14200 : (0 : ℝ) < l' := by exact_mod_cast (show 0 < l' by omega)
  have h1 : coreArithmeticDef_22 l - coreArithmeticDef_22 l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    unfold coreArithmeticDef_22; field_simp
  have h2 : (1 : ℝ) ≤ |(l' : ℝ) - l| := by
    have h := Int.one_le_abs (sub_ne_zero.2 (show (l' : ℤ) ≠ l by exact_mod_cast Ne.symm coeff_ne_zero_of_val_lem))
    exact_mod_cast h
  have h3 : (l : ℝ) * l' ≤ 4 * (n : ℝ) ^ 2 := by
    have a1 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    have a2 : (l' : ℝ) ≤ 2 * n := by exact_mod_cast (show l' ≤ 2 * n by omega)
    nlinarith
  rw [h1, abs_div, abs_of_pos (mul_pos h_ne_zero_hyp_608 h_le_hyp_14200)]
  exact div_le_div₀ (abs_nonneg _) h2 (mul_pos h_ne_zero_hyp_608 h_le_hyp_14200) h3

theorem matrix_linear_eq_lem_7446 {T : Finset ℕ} {e D l : ℕ} (hT : T.card = e + 2) (h0 : ∀ l ∈ T, l ≠ 0) (hl : l ∈ T)
    (hD : 0 < D) (m : ℝ) :
    m / (D * (l : ℝ) ^ e) / ∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') =
      (∏ l' ∈ T, (l' : ℝ)) / D * (m / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)) := by
  have h_ne_zero_hyp_608 : (l : ℝ) ≠ 0 := by exact_mod_cast h0 l hl
  have h_abs_hyp_36 : ∀ l' ∈ T.erase l, coreArithmeticDef_22 l - coreArithmeticDef_22 l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    intro l' hl'
    have : (l' : ℝ) ≠ 0 := by exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
    unfold coreArithmeticDef_22; field_simp
  have hP : ∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') =
      (∏ l' ∈ T.erase l, ((l' : ℝ) - l)) / ((l : ℝ) ^ (e + 1) * ∏ l' ∈ T.erase l, (l' : ℝ)) := by
    rw [Finset.prod_congr rfl h_abs_hyp_36, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const,
      Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega]
  have hπ : ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hQ : ∏ l' ∈ T.erase l, (l' : ℝ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hP, ← Finset.mul_prod_erase T (fun l' => (l' : ℝ)) hl]
  field_simp
  ring

theorem abs_sum_le_of_card_lem_2 {T : Finset ℕ} {n W e : ℕ} (hT : T.card = e + 2) (h_eq_hyp_5894 : T ⊆ Finset.Icc n
    (n + W))
    (m : ℕ → ℤ) (hs : ∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0) :
    1 ≤ |∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)| * ((W : ℝ) + 1) ^ ((e + 1) *
        (e + 2)) := by
  set q : ℕ → ℝ := fun l => ∏ l' ∈ T.erase l, ((l' : ℝ) - l) with hq
  have polynomial_rings_eq_lem_1442 : ∀ l ∈ T, q l ≠ 0 := by
    intro l _
    rw [hq, Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hint : (∑ l ∈ T, (m l : ℝ) / q l) * ∏ l ∈ T, q l =
      ((∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'') : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_prod_erase T q hl]
    field_simp [polynomial_rings_eq_lem_1442 l hl]
    rfl
  have val_fld_2332 : ∀ l ∈ T, ∀ l' ∈ T, |(l' : ℝ) - l| ≤ (W : ℝ) + 1 := by
    intro l hl l' hl'
    have a := Finset.mem_Icc.1 (h_eq_hyp_5894 hl)
    have b := Finset.mem_Icc.1 (h_eq_hyp_5894 hl')
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast a.1
    have a2 : (l : ℝ) ≤ n + W := by exact_mod_cast a.2
    have mvpoly_poly_eq_lem_1986 : (n : ℝ) ≤ l' := by exact_mod_cast b.1
    have polynomial_rings_eq_lem_4406 : (l' : ℝ) ≤ n + W := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith
  have mvpoly_poly_tot_deg_le_lem_206 : |∏ l ∈ T, q l| ≤ ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ T, |q l| ≤ ∏ _l ∈ T, ((W : ℝ) + 1) ^ (e + 1) := by
          refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
          rw [hq, Finset.abs_prod]
          calc ∏ l' ∈ T.erase l, |(l' : ℝ) - l| ≤ ∏ _l' ∈ T.erase l, ((W : ℝ) + 1) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                  fun l' hl' => val_fld_2332 l hl l' (Finset.mem_of_mem_erase hl')
            _ = ((W : ℝ) + 1) ^ (e + 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hl, hT,
                    show e + 2 - 1 = e + 1 by omega]
      _ = ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by rw [Finset.prod_const, hT, ← pow_mul]
  have h_prod_ne_zero_hyp : ∏ l ∈ T, q l ≠ 0 := Finset.prod_ne_zero_iff.2 polynomial_rings_eq_lem_1442
  set z : ℤ := ∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'')
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hint
    exact mul_ne_zero hs h_prod_ne_zero_hyp hint
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← hint, abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (abs_nonneg _))

theorem norm_sum_le_of_card_lem_4 {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_eq_hyp_5894 : T ⊆ Finset.Icc n (n + W)) (f : ℕ → ℂ) {E : ℝ} (hf : ∀ l ∈ T, ‖f l‖ ≤ E) :
    ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') : ℝ) : ℂ)‖ ≤
      ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ l ∈ T, ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ ≤ |∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l')| := by
    intro l hl
    have h : ∏ _l' ∈ T.erase l, (1 / (4 * (n : ℝ) ^ 2)) ≤ ∏ l' ∈ T.erase l, |coreArithmeticDef_22 l - coreArithmeticDef_22 l'| :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l' hl' =>
        abs_le_lem_430 hn hW (h_eq_hyp_5894 hl) (h_eq_hyp_5894 (Finset.mem_of_mem_erase hl'))
            (Finset.ne_of_mem_erase hl').symm
    rwa [Finset.prod_const, Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega,
        one_div,
      inv_pow, ← Finset.abs_prod] at h
  have hpos : 0 < ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ := by positivity
  calc ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') : ℝ) : ℂ)‖
      ≤ ∑ l ∈ T, ‖f l / ((∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ T, E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← div_inv_eq_mul]
      exact div_le_div₀ ((norm_nonneg _).trans (hf l hl)) (hf l hl) hpos (hP l hl)
    _ = ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      rw [Finset.sum_const, hT, nsmul_eq_mul]
      push_cast
      ring

theorem polynomial_rings_eq_lem_2114 (η : PowerSeries ℂ) {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    ∑ l ∈ T, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) /
        ((∏ l' ∈ T.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (sumProdDef_12 coreArithmeticDef_22 T j : ℂ) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : ℂ, (PowerSeries.trunc (M + 1) η).eval z =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j η * z ^ j := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt η M)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [PowerSeries.coeff_trunc, Finset.mem_range.1 hj]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, sumProdDef_12, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [coreArithmeticDef_22]
  push_cast
  ring

theorem abs_le_of_card_lem_4 {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_eq_hyp_5894 : T ⊆ Finset.Icc n (n + W)) (j : ℕ) :
    |sumProdDef_12 coreArithmeticDef_22 T j| ≤ ((e : ℝ) + 2) ^ j * (1 / (n : ℝ)) ^ (j - (e + 1)) ∧
      (e + 1 ≤ j → (1 / (2 * (n : ℝ))) ^ (j - (e + 1)) ≤ sumProdDef_12 coreArithmeticDef_22 T j) := by
  have hinj : Set.InjOn coreArithmeticDef_22 T := inj_eq_lem_146.injOn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  have hab : ∀ l ∈ T, 1 / (2 * (n : ℝ)) ≤ coreArithmeticDef_22 l ∧ coreArithmeticDef_22 l ≤ 1 / n := by
    intro l hl
    have h := Finset.mem_Icc.1 (h_eq_hyp_5894 hl)
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast h.1
    have a2 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    unfold coreArithmeticDef_22
    exact ⟨one_div_le_one_div_of_le (by linarith) a2, one_div_le_one_div_of_le core_arithmetic_le_lem_1142 a1⟩
  rcases lt_or_ge j (e + 1) with hj | hj
  · rw [(card_eq_zero_lem_12 coreArithmeticDef_22 (e + 1) T (by omega) hinj).1 j hj, abs_zero]
    exact ⟨by positivity, fun h => absurd h (not_le.2 hj)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨lo, up⟩ := card_le_lem_1136 coreArithmeticDef_22 (a := 1 / (2 * (n : ℝ))) (b := 1 / n) (by positivity)
        (e + 1) d T
      (by omega) hinj hab
    rw [show e + 1 + d - (e + 1) = d by omega]
    have h0 : 0 ≤ sumProdDef_12 coreArithmeticDef_22 T (e + 1 + d) := (pow_nonneg (by positivity) d).trans lo
    refine ⟨?_, fun _ => lo⟩
    rw [abs_of_nonneg h0]
    refine up.trans ?_
    have h2 : (((e + 1 : ℕ) : ℝ) + 1) ^ d ≤ ((e : ℝ) + 2) ^ (e + 1 + d) := by
      push_cast
      rw [show (e : ℝ) + 1 + 1 = e + 2 by ring]
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) (by omega)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end CoreArithmeticNs106

open CoreArithmeticNs106 in
theorem contNormDef : CoreArithmeticNs106 := by
  classical
  intro η e D W hD hj
  obtain ⟨h_le_hyp_6652, hc0⟩ := Nat.find_spec hj
  set ideal_zmod_eventually_lem := Nat.find hj with hj0
  refine ⟨e + ideal_zmod_eventually_lem + 2, fun M hM B => ?_⟩
  set d0 := ideal_zmod_eventually_lem - (e + 1) with core_arithmetic_exists_lem_828
  set val_lt_lem_128 := ‖PowerSeries.coeff ideal_zmod_eventually_lem η‖ with hcj
  have h_eq_hyp_9806 : 0 < val_lt_lem_128 := norm_pos_iff.2 hc0
  set C1 : ℝ := ∑ j ∈ Finset.range M, ‖PowerSeries.coeff j η‖ * ((e : ℝ) + 2) ^ j with val_fld_5610
  set MatrixLinearNs1582 : ℝ := ((e : ℝ) + 2) * |B| * 4 ^ (e + 1) with val_fld_1626
  have h_le_hyp_5040 : 0 ≤ C1 := Finset.sum_nonneg fun j _ => by positivity
  have h_le_hyp_240 : 0 ≤ MatrixLinearNs1582 := by positivity
  set K := (e + 1) * (e + 2) with hK
  obtain ⟨N, hN⟩ := exists_nat_gt ((C1 + MatrixLinearNs1582) * 2 ^ d0 / val_lt_lem_128 + (C1 + MatrixLinearNs1582) * D * ((W : ℝ) + 1) ^ K)
  refine ⟨max N (max W 1), fun n hn T h_eq_hyp_5894 hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have h_step_hyp_54628 : W ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  by_contra hcard
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (show e + 2 ≤ T.card by omega)
  have h_mem_hyp_1024 : S ⊆ Finset.Icc n (n + W) := hST.trans h_eq_hyp_5894
  have hS0 : ∀ l ∈ S, l ≠ 0 := fun l hl => by have := (Finset.mem_Icc.1 (h_mem_hyp_1024 hl)).1; omega
  choose! m hm using hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / (n : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one core_arithmetic_le_lem_1142]; exact hnR
  have h_nat_deg_hyp_74 : u * n = 1 := by rw [hu]; field_simp
  set P : ℕ → ℝ := fun l => ∏ l' ∈ S.erase l, (coreArithmeticDef_22 l - coreArithmeticDef_22 l') with hP
  set MatrixLinearNs1698 : ℝ := ∑ l ∈ S, (m l : ℝ) / (D * (l : ℝ) ^ e) / P l with h_le_hyp_866
  set MvpolyPolyStruct142 : ℂ := ∑ l ∈ S, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) / (P l : ℂ) with h_eq_hyp_7458
  set err : ℕ → ℂ := fun l =>
    (m l : ℂ) / (D * (l : ℂ) ^ e) - (PowerSeries.trunc M η).eval (1 / (l : ℂ)) with h_sum_hyp_8
  set h_step_hyp_59774 : ℂ := ∑ l ∈ S, err l / (P l : ℂ) with hDE
  set S0 : ℝ := ∑ l ∈ S, (m l : ℝ) / ∏ l' ∈ S.erase l, ((l' : ℝ) - l) with h_step_hyp_13764
  have hsplit : (MatrixLinearNs1698 : ℂ) = MvpolyPolyStruct142 + h_step_hyp_59774 := by
    rw [h_le_hyp_866, h_eq_hyp_7458, hDE, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_div]
    simp only [h_sum_hyp_8]
    ring
  have h_step_hyp_38208 : MatrixLinearNs1698 = (∏ l ∈ S, (l : ℝ)) / D * S0 := by
    rw [h_le_hyp_866, h_step_hyp_13764, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => matrix_linear_eq_lem_7446 hS hS0 hl hD (m l)
  have h_norm_le_hyp_112 : ‖h_step_hyp_59774‖ ≤ MatrixLinearNs1582 * u ^ (d0 + 1) := by
    have hE : ∀ l ∈ S, ‖err l‖ ≤ |B| * u ^ M := by
      intro l hl
      have h1 := hm l (hST hl)
      have val_fld_1682 : (n : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 (h_mem_hyp_1024 hl)).1
      have h2 : (1 / (l : ℝ)) ^ M ≤ u ^ M :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le core_arithmetic_le_lem_1142 val_fld_1682) M
      calc ‖err l‖ ≤ B * (1 / (l : ℝ)) ^ M := h1
        _ ≤ |B| * (1 / (l : ℝ)) ^ M := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
        _ ≤ |B| * u ^ M := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    have h3 := norm_sum_le_of_card_lem_4 hn1 h_step_hyp_54628 hS h_mem_hyp_1024 err hE
    have h4 : u ^ M * (n : ℝ) ^ (2 * (e + 1)) ≤ u ^ (d0 + 1) := by
      obtain ⟨R, hR⟩ : ∃ R, M = R + 2 * (e + 1) := ⟨M - 2 * (e + 1), by omega⟩
      rw [hR, pow_add, mul_assoc, ← mul_pow, h_nat_deg_hyp_74, one_pow, mul_one]
      exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    calc ‖h_step_hyp_59774‖ ≤ ((e : ℝ) + 2) * (|B| * u ^ M) * (4 * (n : ℝ) ^ 2) ^ (e + 1) := h3
      _ = MatrixLinearNs1582 * (u ^ M * (n : ℝ) ^ (2 * (e + 1))) := by rw [val_fld_1626]; ring
      _ ≤ MatrixLinearNs1582 * u ^ (d0 + 1) := mul_le_mul_of_nonneg_left h4 h_le_hyp_240
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : MvpolyPolyStruct142 = ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (sumProdDef_12 coreArithmeticDef_22 S j : ℂ) :=
    polynomial_rings_eq_lem_2114 η (by omega) S
  have h_norm_le_hyp_166 : ‖MvpolyPolyStruct142‖ ≤ C1 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444, val_fld_5610]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (abs_le_of_card_lem_4 hn1 h_step_hyp_54628 hS h_mem_hyp_1024 j).1.trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0.le hu1)
  have h_step_hyp_23580 : val_lt_lem_128 * (u ^ d0 * (1 / 2) ^ d0) - C1 * u ^ (d0 + 1) ≤ ‖MvpolyPolyStruct142‖ := by
    have h_mem_hyp_2078 : ideal_zmod_eventually_lem ∈ Finset.range M := Finset.mem_range.2 (by omega)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444, ← Finset.add_sum_erase _ _ h_mem_hyp_2078]
    set a : ℂ := PowerSeries.coeff ideal_zmod_eventually_lem η * (sumProdDef_12 coreArithmeticDef_22 S ideal_zmod_eventually_lem : ℂ) with h_step_hyp_7092
    set b : ℂ := ∑ j ∈ (Finset.range M).erase ideal_zmod_eventually_lem, PowerSeries.coeff j η *
        (sumProdDef_12 coreArithmeticDef_22 S j : ℂ) with h_step_hyp_47810
    have ha : val_lt_lem_128 * (u ^ d0 * (1 / 2) ^ d0) ≤ ‖a‖ := by
      have h := (abs_le_of_card_lem_4 hn1 h_step_hyp_54628 hS h_mem_hyp_1024 ideal_zmod_eventually_lem).2 (by omega)
      have hpos : 0 ≤ sumProdDef_12 coreArithmeticDef_22 S ideal_zmod_eventually_lem := (pow_nonneg (by positivity) _).trans h
      rw [h_step_hyp_7092, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (norm_nonneg _)
      rw [hu, core_arithmetic_exists_lem_828]
      ring
    have hb : ‖b‖ ≤ C1 * u ^ (d0 + 1) := by
      rw [h_step_hyp_47810]
      refine (norm_sum_le _ _).trans ?_
      rw [val_fld_5610, Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hjm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hjm) with hlt | hgt
      · rcases lt_or_ge j (e + 1) with h_le_hyp_13486 | h_le_hyp_13486
        · rw [(card_eq_zero_lem_12 coreArithmeticDef_22 (e + 1) S (by omega) inj_eq_lem_146.injOn).1 j h_le_hyp_13486, abs_zero,
            mul_zero]
          positivity
        · have hc : PowerSeries.coeff j η = 0 := by
            have artin_galois_exists_of_submodule_matrix_lem := Nat.find_min hj hlt
            by_contra coeff_ne_zero_of_val_lem
            exact artin_galois_exists_of_submodule_matrix_lem ⟨by omega, coeff_ne_zero_of_val_lem⟩
          rw [hc, norm_zero, zero_mul]
          positivity
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (abs_le_of_card_lem_4 hn1 h_step_hyp_54628 hS h_mem_hyp_1024 j).1.trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))
        exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    have hab := norm_add_le (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at hab
    linarith
  have h_le_hyp_11796 : (C1 + MatrixLinearNs1582) * 2 ^ d0 / val_lt_lem_128 + (C1 + MatrixLinearNs1582) * D * ((W : ℝ) + 1) ^ K < n :=
    hN.trans_le (by exact_mod_cast hnN)
  have hX1 : 0 ≤ (C1 + MatrixLinearNs1582) * 2 ^ d0 / val_lt_lem_128 := by positivity
  have hX2 : 0 ≤ (C1 + MatrixLinearNs1582) * D * ((W : ℝ) + 1) ^ K := by positivity
  by_cases hz : S0 = 0
  · have h_step_hyp_48386 : MatrixLinearNs1698 = 0 := by rw [h_step_hyp_38208, hz, mul_zero]
    rw [h_step_hyp_48386, Complex.ofReal_zero] at hsplit
    have heq : ‖MvpolyPolyStruct142‖ = ‖h_step_hyp_59774‖ := by rw [eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
    have key : val_lt_lem_128 * (u ^ d0 *    (1 / 2) ^ d0) ≤ (C1 + MatrixLinearNs1582) * (u ^ d0 * u) := by
      have h := h_step_hyp_23580.trans (heq.le.trans h_norm_le_hyp_112)
      rw [pow_succ] at h
      linarith
    have hw : 0 < u ^ d0 := pow_pos   hu0 _
    have linear_recurrence_eq_lem_500 : val_lt_lem_128 * (1 / 2) ^ d0 ≤ (C1 + MatrixLinearNs1582) * u := by
      have h : u ^ d0 * (val_lt_lem_128 *    (1 / 2) ^ d0) ≤ u ^ d0 * ((C1 + MatrixLinearNs1582) * u) := by linarith
      exact le_of_mul_le_mul_left     h hw
    have linear_recurrence_eq_lem_320 : val_lt_lem_128 * (1 / 2) ^ d0 * n ≤ C1 + MatrixLinearNs1582 := by
      have h := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 core_arithmetic_le_lem_1142.le
      rw [mul_assoc (C1 + MatrixLinearNs1582),   h_nat_deg_hyp_74, mul_one] at h
      exact h
    have linear_recurrence_eq_lem_844 : val_lt_lem_128 * n ≤ (C1 + MatrixLinearNs1582) * 2 ^ d0 := by
      have h := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 (by positivity : (0 : ℝ) ≤ 2 ^ d0)
      have h2 : ((1 : ℝ) / 2)         ^ d0 * 2 ^ d0 = 1 := by rw [← mul_pow]; norm_num
      calc val_lt_lem_128 * n = val_lt_lem_128 * ((1 / 2) ^ d0 * 2 ^ d0) * n := by rw [h2, mul_one]
        _ = val_lt_lem_128 * (1 / 2) ^ d0    * n * 2 ^ d0 := by ring
        _ ≤ _ := h
    have linear_recurrence_eq_lem_372 : (n : ℝ) ≤ (C1 +    MatrixLinearNs1582) * 2 ^ d0 / val_lt_lem_128 := by
      rw [le_div_iff₀ h_eq_hyp_9806]
      linarith
    linarith
  · have h1 := abs_sum_le_of_card_lem_2 hS h_mem_hyp_1024 m hz
    have hL : (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) := by
      have h : ∏ _l ∈ S, (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => core_arithmetic_le_lem_1142.le) fun l hl => by exact_mod_cast (Finset.mem_Icc.1
            (h_mem_hyp_1024 hl)).1
      rw [Finset.prod_const, hS] at h
      exact (le_self_pow₀ hnR (by omega)).trans h
    have h_abs_le_hyp_74 : |MatrixLinearNs1698| ≤ C1 + MatrixLinearNs1582 := by
      have h : ‖(MatrixLinearNs1698 : ℂ)‖ ≤ ‖MvpolyPolyStruct142‖ + ‖h_step_hyp_59774‖ := by rw [hsplit]; exact norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1 : u ^ (d0 + 1) ≤ 1) h_le_hyp_240
      linarith
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (n : ℝ) * |S0| ≤ D * |MatrixLinearNs1698| := by
      have h_le_hyp_4022 : (0 : ℝ) < ∏ l ∈ S, (l : ℝ) := core_arithmetic_le_lem_1142.trans_le hL
      have h : (D : ℝ) * ((∏ l ∈ S, (l : ℝ)) / D * |S0|) = (∏ l ∈ S, (l : ℝ)) * |S0| := by
        field_simp
      rw [h_step_hyp_38208, abs_mul, abs_div, abs_of_pos h_le_hyp_4022, abs_of_pos hD0, h]
      exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    have h3 : (n : ℝ) ≤ (C1 + MatrixLinearNs1582) * D * ((W : ℝ) + 1) ^ K := by
      have h_eq_hyp_8676 : 0 ≤ ((W : ℝ) + 1) ^ K := by positivity
      calc (n : ℝ) ≤ n * (|S0| * ((W : ℝ) + 1) ^ K) := le_mul_of_one_le_right core_arithmetic_le_lem_1142.le h1
        _ = n * |S0| * ((W : ℝ) + 1) ^ K := by ring
        _ ≤ D * |MatrixLinearNs1698| * ((W : ℝ) + 1) ^ K := mul_le_mul_of_nonneg_right h2 h_eq_hyp_8676
        _ ≤ D * (C1 + MatrixLinearNs1582) * ((W : ℝ) + 1) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_abs_le_hyp_74 hD0.le) h_eq_hyp_8676
        _ = (C1 + MatrixLinearNs1582) * D * ((W : ℝ) + 1) ^ K := by ring
    linarith

end Arithmetic2.Deduction.RationalValues
