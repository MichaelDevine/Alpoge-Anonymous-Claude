module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CardAbsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332

namespace CombinatoricsGraphNs918

def IsAbsLePred14 (x : Fin 3 → ℤ) : Fin 3 :=
  Classical.choose (Finset.univ.exists_max_image (fun l => |x l|) Finset.univ_nonempty)

theorem abs_le_lem_286 (x : Fin 3 → ℤ) (l : Fin 3) : |x l| ≤ |x (IsAbsLePred14 x)| :=
  (Classical.choose_spec (Finset.univ.exists_max_image (fun l => |x l|) Finset.univ_nonempty)).2 l
    (Finset.mem_univ l)

def IsLogNeZeroPred (ρ : ℝ) (x : Fin 3 → ℤ) : Fin 3 × Bool × ℤ × ℤ :=
  (IsAbsLePred14 x, decide (0 ≤ x (IsAbsLePred14 x)), ⌊(x (IsAbsLePred14 x + 1) : ℝ) / ρ⌋,
    ⌊(x (IsAbsLePred14 x + 2) : ℝ) / ρ⌋)

theorem combinatorics_graph_lt_lem_72 (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

theorem combinatorics_graph_eq_lem_5248 {x : Fin 3 → ℤ} {m : ℕ} (h : coreArithmeticDef_812 x = m) (i : Fin 3) :
    (x i : ℝ) ^ 2 + (x (i + 1) : ℝ) ^ 2 + (x (i + 2) : ℝ) ^ 2 = m := by
  have h' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
    simpa [coreArithmeticDef_812, dotProduct, Fin.sum_univ_three] using h
  have h'' : (x 0 : ℝ) * x 0 + x 1 * x 1 + x 2 * x 2 = m := by exact_mod_cast h'
  fin_cases i <;> simp <;> linarith

theorem abs_lt_lem_256 {ρ a b : ℝ} (hρ : 0 < ρ) (h : ⌊a / ρ⌋ = ⌊b / ρ⌋) : |a - b| < ρ := by
  have h1 := Int.floor_le (a / ρ)
  have h2 := Int.lt_floor_add_one (a / ρ)
  have h3 := Int.floor_le (b / ρ)
  have h4 := Int.lt_floor_add_one (b / ρ)
  rw [h] at h1 h2
  have e : a - b = ρ * (a / ρ - b / ρ) := by field_simp
  have hlt : |a / ρ - b / ρ| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul, abs_of_pos hρ]
  exact mul_lt_of_lt_one_right hρ hlt

theorem abs_le_lem_1998 {a b p q u v ρ : ℝ} (hsum : a ^ 2 + p ^ 2 + u ^ 2 = b ^ 2 + q ^ 2 + v ^ 2)
    (hp : |p| ≤ |a|) (hu : |u| ≤ |a|) (hq : |q| ≤ |b|) (core_arithmetic_eq_lem_15176 : |v| ≤ |b|) (hpq : |p - q| < ρ)
    (huv : |u - v| < ρ) (hab : 0 ≤ a * b) : |a - b| ≤ 2 * ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hpq
  have hs : |a + b| = |a| + |b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
    · have hz : a * b = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha hb) hab
      rcases mul_eq_zero.1 hz with h | h <;> simp [h]
    · have hz : a * b = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha hb) hab
      rcases mul_eq_zero.1 hz with h | h <;> simp [h]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]
      ring
  have e1 : |p ^ 2 - q ^ 2| ≤ ρ * (|a| + |b|) := by
    rw [show p ^ 2 - q ^ 2 = (p - q) * (p + q) by ring, abs_mul]
    have := abs_add_le p q
    calc |p - q| * |p + q| ≤ ρ * |p + q| := mul_le_mul_of_nonneg_right hpq.le (abs_nonneg _)
      _ ≤ ρ * (|a| + |b|) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
  have e2 : |u ^ 2 - v ^ 2| ≤ ρ * (|a| + |b|) := by
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    have := abs_add_le u v
    calc |u - v| * |u + v| ≤ ρ * |u + v| := mul_le_mul_of_nonneg_right huv.le (abs_nonneg _)
      _ ≤ ρ * (|a| + |b|) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
  have matrix_linear_eq_lem_9940 : |a - b| * (|a| + |b|) ≤ 2 * ρ * (|a| + |b|) := by
    rw [show |a - b| * (|a| + |b|) = |(a - b) * (a + b)| by rw [abs_mul, hs], show (a - b) * (a + b) = (q ^ 2 - p ^ 2) + (v ^ 2 - u ^ 2) by linear_combination hsum]
    calc |(q ^ 2 - p ^ 2) + (v ^ 2 - u ^ 2)| ≤ |q ^ 2 - p ^ 2| + |v ^ 2 - u ^ 2| := abs_add_le _ _
      _ = |p ^ 2 - q ^ 2| + |u ^ 2 - v ^ 2| := by rw [abs_sub_comm (q ^ 2), abs_sub_comm (v ^ 2)]
      _ ≤ 2 * ρ * (|a| + |b|) := by linarith
  rcases (add_nonneg (abs_nonneg a) (abs_nonneg b)).eq_or_lt with h0 | hpos
  · have ha : a = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
    have hb : b = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
    rw [ha, hb, sub_zero, abs_zero]
    linarith
  · exact le_of_mul_le_mul_right matrix_linear_eq_lem_9940 hpos

theorem abs_le_lem_2448 {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x y : Fin 3 → ℤ} (hx : coreArithmeticDef_812 x = m)
    (hy : coreArithmeticDef_812 y = m) (h : IsLogNeZeroPred ρ x = IsLogNeZeroPred ρ y) (l : Fin 3) : |((x l - y l : ℤ) : ℝ)| ≤ 4 * ρ := by
  simp only [IsLogNeZeroPred, Prod.mk.injEq] at h
  obtain ⟨hi, hd, h1, h2⟩ := h
  set i := IsAbsLePred14 x
  have hyp : ∀ l, |(y l : ℝ)| ≤ |(y i : ℝ)| := fun l => by
    have := abs_le_lem_286 y l
    rw [← hi] at this
    exact_mod_cast this
  have hxp : ∀ l, |(x l : ℝ)| ≤ |(x i : ℝ)| := fun l => by exact_mod_cast abs_le_lem_286 x l
  rw [← hi] at hd h1 h2
  have h_step_hyp_63322 : (0 ≤ x i ↔ 0 ≤ y i) := by simpa using hd
  have hmul : (0 : ℝ) ≤ (x i : ℝ) * (y i : ℝ) := by
    have : 0 ≤ x i * y i := by
      rcases lt_or_ge (x i) 0 with hn | hn
      · have : y i < 0 := by
          by_contra h'
          exact absurd (h_step_hyp_63322.2 (not_lt.1 h')) (not_le.2 hn)
        nlinarith
      · exact mul_nonneg hn (h_step_hyp_63322.1 hn)
    exact_mod_cast this
  have d1 := abs_lt_lem_256 hρ h1
  have d2 := abs_lt_lem_256 hρ h2
  have dom : |(x i : ℝ) - y i| ≤ 2 * ρ :=
    abs_le_lem_1998 (by rw [combinatorics_graph_eq_lem_5248 hx i, combinatorics_graph_eq_lem_5248 hy i]) (hxp _) (hxp _) (hyp _)
      (hyp _) d1 d2 hmul
  push_cast
  rcases combinatorics_graph_lt_lem_72 i l with rfl | rfl | rfl <;> linarith

theorem card_le_of_abs_lem_2 {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (S : Finset (Fin 3 → ℤ)) (l : Fin 3)
    (hS : ∀ x ∈ S, ∀ y ∈ S, |((x l - y l : ℤ) : ℝ)| ≤ r) :
    ((S.image fun x => ⌊(x l : ℝ) / ρ⌋).card : ℝ) ≤ r / ρ + 2 := by
  set A := S.image fun x => ⌊(x l : ℝ) / ρ⌋
  rcases A.eq_empty_or_nonempty with h | coeff_ne_zero_of_val_lem
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  have hsub : A ⊆ Finset.Icc (A.min' coeff_ne_zero_of_val_lem) (A.max' coeff_ne_zero_of_val_lem) := fun z hz =>
    Finset.mem_Icc.2 ⟨A.min'_le z hz, A.le_max' z hz⟩
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (A.min'_mem coeff_ne_zero_of_val_lem)
  obtain ⟨y, hy, h_step_hyp_28484⟩ := Finset.mem_image.1 (A.max'_mem coeff_ne_zero_of_val_lem)
  have hle : A.min' coeff_ne_zero_of_val_lem ≤ A.max' coeff_ne_zero_of_val_lem := A.min'_le _ (A.max'_mem coeff_ne_zero_of_val_lem)
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hcard : (A.card : ℤ) ≤ A.max' coeff_ne_zero_of_val_lem + 1 - A.min' coeff_ne_zero_of_val_lem := by
    have := Int.toNat_of_nonneg (by omega : 0 ≤ A.max' coeff_ne_zero_of_val_lem + 1 - A.min' coeff_ne_zero_of_val_lem)
    omega
  have h_card_le_hyp_198 : (A.card : ℝ) ≤ ((A.max' coeff_ne_zero_of_val_lem + 1 - A.min' coeff_ne_zero_of_val_lem : ℤ) : ℝ) := by exact_mod_cast hcard
  have key : ((A.max' coeff_ne_zero_of_val_lem : ℤ) : ℝ) - ((A.min' coeff_ne_zero_of_val_lem : ℤ) : ℝ) < r / ρ + 1 := by
    rw [← hxe, ← h_step_hyp_28484]
    have f1 := Int.floor_le ((y l : ℝ) / ρ)
    have f2 := Int.lt_floor_add_one ((x l : ℝ) / ρ)
    have hd : ((y l : ℝ) - x l) / ρ ≤ r / ρ := by
      apply div_le_div_of_nonneg_right _ hρ.le
      have := hS y hy x hx
      push_cast at this
      exact (le_abs_self _).trans this
    rw [sub_div] at hd
    linarith
  push_cast at h_card_le_hyp_198
  linarith

theorem combinatorics_graph_subset_lem_14 (ρ : ℝ) (S : Finset (Fin 3 → ℤ)) :
    S.image (IsLogNeZeroPred ρ) ⊆ (Finset.univ : Finset (Fin 3 × Bool)).biUnion fun p =>
      ((S.image fun x => ⌊(x (p.1 + 1) : ℝ) / ρ⌋) ×ˢ (S.image fun x => ⌊(x (p.1 + 2) : ℝ) / ρ⌋)).image
        fun z => (p.1, p.2, z.1, z.2) := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  rw [Finset.mem_biUnion]
  refine ⟨(IsAbsLePred14 x, decide (0 ≤ x (IsAbsLePred14 x))), Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  exact ⟨(⌊(x (IsAbsLePred14 x + 1) : ℝ) / ρ⌋, ⌊(x (IsAbsLePred14 x + 2) : ℝ) / ρ⌋),
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩, rfl⟩

theorem card_le_of_abs_lem_18 {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) :
    ((S.image (IsLogNeZeroPred ρ)).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2 := by
  have hN : (S.image (IsLogNeZeroPred ρ)).card ≤ ∑ p : Fin 3 × Bool,
      (S.image fun x => ⌊(x (p.1 + 1) : ℝ) / ρ⌋).card * (S.image fun x => ⌊(x (p.1 + 2) : ℝ) / ρ⌋).card :=
    (Finset.card_le_card (combinatorics_graph_subset_lem_14 ρ S)).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (Finset.card_product _ _).le))
  have hR : ((S.image (IsLogNeZeroPred ρ)).card : ℝ) ≤ ∑ p : Fin 3 × Bool,
      ((S.image fun x => ⌊(x (p.1 + 1) : ℝ) / ρ⌋).card : ℝ) *
        ((S.image fun x => ⌊(x (p.1 + 2) : ℝ) / ρ⌋).card : ℝ) := by exact_mod_cast hN
  refine hR.trans ?_
  calc _ ≤ ∑ _p : Fin 3 × Bool, (r / ρ + 2) * (r / ρ + 2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul (card_le_of_abs_lem_2 hρ hr S _ fun x hx y hy => hS x hx y hy _)
          (card_le_of_abs_lem_2 hρ hr S _ fun x hx y hy => hS x hx y hy _) (Nat.cast_nonneg _) (by positivity)
    _ = 6 * (r / ρ + 2) ^ 2 := by simp; ring

end CombinatoricsGraphNs918

theorem combinatorics_graph_eq_lem_6126 : CombinatoricsGraphNs918 := fun _ ρ hρ =>
  ⟨CombinatoricsGraphNs918.IsLogNeZeroPred ρ, fun _ _ hx hy h => CombinatoricsGraphNs918.abs_le_lem_2448 hρ hx hy h,
    fun _ S hr _ hS => CombinatoricsGraphNs918.card_le_of_abs_lem_18 hρ hr S hS⟩

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
