module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs430Count2

@[expose] public section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

variable (p : ℕ) [Fact p.Prime]

open Classical in
def sumDef_186 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b else 0

theorem sum_eq_lem_1770 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    sumDef_180 p x A = ∑' b, sumDef_186 p x A b := rfl

theorem prime_abs_ne_zero_lem_6 {s m : ℕ} (v : Fin s × Fin m) : wittMvpolyPolyDef_78 p v ≠ 0 := by
  simp [wittMvpolyPolyDef_78, (Fact.out : p.Prime).ne_zero]

theorem card_ncard_abs_le_lem_4 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (prime_abs_ne_zero_lem_6 p v) b).trans hb

theorem abs_le_of_sum_lem_6 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count_2 {b | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ A b} = sumDef_180 p x A * (1 - x)⁻¹ := by
  simp only [count_2, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, sum_eq_lem_1770, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [sumDef_186, if_pos hA, ← sum_le_lem_142]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [sumDef_186, Set.indicator_apply, hA]

theorem combinatorics_graph_lt_of_abs_lem_4 {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

theorem abs_sum_le_lem_162 {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (h_step_hyp_16180 : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b} ≤
      (∑ i, (sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) +
          sumDef_180 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (wittSubspaceDef_192 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b}.indicator 1 b := by
        simp only [count_2, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (sumDef_186 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) b +
            sumDef_186 p x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * sumDef_186 p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases h_step_hyp_46168 : ∀ i, |(Finsupp.weight (wittSubspaceDef_192 p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b
                · have h3 : Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold IsAbsLePred2; exact ⟨h_step_hyp_46168, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := sum_le_lem_142 _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (wittMvpolyPolyDef_78 p) b + t * p ^ 2 ^ l) := combinatorics_graph_le_lem_2810 hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by rw [pow_add, pow_mul', h_step_hyp_16180, mul_comm]
                  _ ≤ _ := by rw [sumDef_186, if_pos trivial]; exact le_add_self
        · push_neg at h_step_hyp_46168
          obtain ⟨i, hi⟩ := h_step_hyp_46168
          have hud := combinatorics_graph_lt_of_abs_lem_4 p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b * (1 - x)⁻¹ := sum_le_lem_142 _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  sumDef_186 p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) b +
                    sumDef_186 p x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [sumDef_186, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, sum_eq_lem_1770]

theorem combinatorics_graph_prop_lem_292 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (h_step_hyp_16180 : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
        4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (abs_sum_le_lem_162 p hx1 h_step_hyp_16180 t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine combinatorics_graph_le_lem_1898 ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := combinatorics_graph_le_lem_2810 (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add (combinatorics_graph_le_lem_2538 (htail i t).1)
          ((combinatorics_graph_le_lem_2538 (htail i t).2).trans (combinatorics_graph_le_lem_2358 hq _)))
          (by rw [mul_comm]; exact combinatorics_graph_le_lem_2358 hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

theorem combinatorics_graph_prop_lem_1566 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (h_step_hyp_16180 : x ^ p ^ 2 ^ l = 2⁻¹)
    (h_eq_hyp_2662 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
        4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (h_step_hyp_27294 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | IsAbsLePred2 p l (4 * c') w b} := by
  set Z' := sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | IsAbsLePred2 p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ True} :=
      (abs_le_of_sum_lem_6 p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine combinatorics_graph_le_lem_2358 ?_ _
    simp only [count_2]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : IsAbsLePred2 p l (4 * c') w b <;> by_cases hW : Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (combinatorics_graph_prop_lem_292 p hs hx1 h_step_hyp_16180 htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      combinatorics_graph_le_lem_2982 (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := combinatorics_graph_le_lem_1898 h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_eq_hyp_2662) h4

theorem sum_le_lem_894 {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine combinatorics_graph_le_lem_2982 ?_
          have h3 := combinatorics_graph_le_lem_2880 (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, sum_le_lem_826]
    _ = _ := by push_cast; ring

theorem sum_le_lem_1512 (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine combinatorics_graph_le_lem_2810 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sum_prod_eq_lem_96 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact combinatorics_graph_le_of_sum_lem_14
    _ = _ := mul_comm _ _

theorem combinatorics_graph_prop_lem_288 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (h_step_hyp_16180 : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
        4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | IsAbsLePred2 p l y w b ∧ ¬ IsAbsLePred2 p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧ ¬ IsAbsLePred2 p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | IsAbsLePred2 p l y w b ∧ ¬ IsAbsLePred2 p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * count_2 (D (y - 1) w) := by
    intro w
    refine (supp_sum_le_lem _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine combinatorics_graph_le_lem_2358 ((card_ncard_abs_le_lem_10 _).trans (sum_le_lem_6 fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, IsAbsLePred2] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * count_2 (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => combinatorics_graph_le_lem_2358 (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * count_2 (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          combinatorics_graph_le_lem_2358 (combinatorics_graph_prop_lem_292 p hs hx1 h_step_hyp_16180 htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := combinatorics_graph_le_lem_2358 (sum_le_lem_894 hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem combinatorics_graph_prop_of_ncard_abs_lem_2 {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (sumDef_180 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            count_2 {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => combinatorics_graph_le_lem_2358 ?_ _
        refine (supp_sum_le_lem _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact combinatorics_graph_le_lem_2358 (card_ncard_abs_le_lem_10 _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← abs_le_of_sum_lem_6, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring

theorem combinatorics_graph_prop_lem_458 {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
        4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (sumDef_180 p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), sumDef_180 p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i₀) b) ≤
        4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := combinatorics_graph_le_lem_2538 (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine combinatorics_graph_le_lem_2982 ?_
    have h := combinatorics_graph_le_lem_2880 (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ h_step_hyp_57204 : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          combinatorics_graph_le_lem_2358 (combinatorics_graph_le_lem_1898 (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := combinatorics_graph_le_lem_2358 (sum_le_lem_1512 s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := combinatorics_graph_le_lem_2358 hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430 in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_140 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceEqPred224 p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, h_step_hyp_16180, h_diff_hyp, h_step_hyp_29724, htail⟩ := hM s l hl
  obtain ⟨hK, h_step_hyp_27294⟩ := combinatorics_graph_le_lem_852 hs hg hn₀ hc'
  have h_step_hyp_20744 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_diff_hyp (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have h_step_hyp_55234 : sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_step_hyp_29724 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine combinatorics_graph_exists_of_sum_lem_12 (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 h_step_hyp_20744) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) h_step_hyp_55234)
    ?_ ?_ ?_
  · refine (sum_le_lem_200 (combinatorics_graph_prop_lem_288 p hs hx1.le h_step_hyp_16180 htail g c') ((combinatorics_graph_prop_of_ncard_abs_lem_2 p x g c').trans (combinatorics_graph_prop_lem_458 p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (ncard_sum_le_lem_6 _ (fun w => (card_ncard_abs_le_lem_4 p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, IsAbsLePred2] at hb ⊢
      exact hb.2.1) _ _ (combinatorics_graph_prop_lem_1566 p hs hx1.le h_step_hyp_16180 h_step_hyp_55234 htail h_step_hyp_27294))
    generalize sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := combinatorics_graph_le_lem_328 h1
    omega
