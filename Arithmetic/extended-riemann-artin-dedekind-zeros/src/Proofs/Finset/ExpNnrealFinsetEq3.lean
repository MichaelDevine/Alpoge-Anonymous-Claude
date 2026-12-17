module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem finset_sum_eq_lem_37 {M : Type*} [AddCommMonoid M] (F : ℕ → M) {G m : ℕ} (hG : G ≤ m)
    (h : ∀ j, G ≤ j → F j = 0) : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range G, F j := by
  rw [← Finset.sum_range_add_sum_Ico F hG, Finset.sum_eq_zero (fun j hj => h j (Finset.mem_Ico.1 hj).1), add_zero]

theorem finset_sum_mem_lem_26 (r G : ℕ) :
    ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (r - (l + j)) =
      ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (l + j + 1 - G) := by
  rw [← Finset.sum_range_reflect (fun j => ∑ l ∈ Finset.range (r + 1), (r - (l + j))) G]
  refine Finset.sum_congr rfl fun j hj => ?_
  try dsimp only
  rw [← Finset.sum_range_reflect (fun l => r - (l + (G - 1 - j))) (r + 1)]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_range] at hj hl
  try dsimp only
  omega

theorem finset_sum_lt_lem_16 (r G m : ℕ) (hG : G ≤ m) :
    ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range (r + 1),
      (if j < G then 5 * r + (r - (l + j)) - (l + j + 1 - G) else 0) = 5 * r * (r + 1) * G := by
  rw [finset_sum_eq_lem_37 _ hG]
  · have h1 : ∀ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1),
        (if j < G then 5 * r + (r - (l + j)) - (l + j + 1 - G) else 0) =
        ∑ l ∈ Finset.range (r + 1), (5 * r + (r - (l + j)) - (l + j + 1 - G)) :=
      fun j hj => Finset.sum_congr rfl fun l _ => if_pos (Finset.mem_range.1 hj)
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (5 * r + (r - (l + j)) - (l + j + 1 - G)) +
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (l + j + 1 - G) =
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), 5 * r +
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (r - (l + j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_range] at hj hl
      omega
    rw [finset_sum_mem_lem_26 r G] at h2
    have h3 : ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), 5 * r = 5 * r * (r + 1) * G := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [h3] at h2
    exact Nat.add_right_cancel h2
  · intro j hj
    exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

theorem nnreal_lt_lem_22 (r : ℕ) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) :
    ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) =
      ((if j < g k then 5 * r + (r - (l + j)) - (l + j + 1 - g k) else 0 : ℕ) : ℝ) / (10 * (r : ℝ)) := by
  unfold nnrealDef_104
  split_ifs
  · rw [← NNReal.coe_natCast (5 * r + (r - (l + j)) - (l + j + 1 - g k))]
    congr 2
  · simp

theorem nnreal_lt_lem_8 (g : ℤ → ℕ) (j : ℕ) (k : ℤ) :
    ((aux_sym_2427.aux_decl_583 g j k : ℝ≥0) : ℝ) = if j < g k then 1 else 0 := by
  unfold aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem nnreal_finset_mem_lem_2 (m r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (hg : ∀ k, g k ≤ m) (k : ℤ) :
    ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) =
      ((r : ℝ) + 1) / 2 * ∑ j ∈ Finset.range m, ((aux_sym_2427.aux_decl_583 g j k : ℝ≥0) : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have e1 : ∀ j, ∑ l : Fin (r + 1), ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) =
      ((∑ l ∈ Finset.range (r + 1), (if j < g k then 5 * r + (r - (l + j)) - (l + j + 1 - g k) else 0) : ℕ) : ℝ) /
        (10 * (r : ℝ)) := by
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun l => ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ)) (r + 1), Nat.cast_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => nnreal_lt_lem_22 r g l j k
  have hA : ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) =
      ((5 * r * (r + 1) * g k : ℕ) : ℝ) / (10 * (r : ℝ)) := by
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, ← Nat.cast_sum, finset_sum_lt_lem_16 r (g k) m (hg k)]
  have hB : ∑ j ∈ Finset.range m, ((aux_sym_2427.aux_decl_583 g j k : ℝ≥0) : ℝ) = (g k : ℝ) := by
    rw [finset_sum_eq_lem_37 _ (hg k)]
    · have h1 : ∀ j ∈ Finset.range (g k), ((aux_sym_2427.aux_decl_583 g j k : ℝ≥0) : ℝ) = 1 :=
        fun j hj => by rw [nnreal_lt_lem_8, if_pos (Finset.mem_range.1 hj)]
      rw [Finset.sum_congr rfl h1]
      simp
    · intro j hj
      rw [nnreal_lt_lem_8, if_neg (by omega)]
  rw [hA, hB]
  push_cast
  field_simp
  ring

theorem sum_eq_lem_294 (η : ℝ) (m r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (hg : ∀ k, g k ≤ m) (k₀ k₁ : ℤ) :
    ∑ l : Fin (r + 1), aux_sym_2427.wt (nnrealDef_104 r g l) η m k₀ k₁ = ((r : ℝ) + 1) / 2 * aux_sym_2427.wt (aux_sym_2427.aux_decl_583 g) η m k₀ k₁ := by
  simp only [aux_sym_2427.wt]
  calc _ = ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ∑ k ∈ Finset.Ico k₀ k₁,
        ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁, ∑ l : Fin (r + 1),
        ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.Ico k₀ k₁, ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1),
        ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Ico k₀ k₁, (∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((nnrealDef_104 r g l j k : ℝ≥0) : ℝ)) *
        (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by simp only [Finset.sum_mul]
    _ = ∑ k ∈ Finset.Ico k₀ k₁, (((r : ℝ) + 1) / 2 * ∑ j ∈ Finset.range m, ((aux_sym_2427.aux_decl_583 g j k : ℝ≥0) : ℝ)) *
        (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
      Finset.sum_congr rfl fun k _ => by rw [nnreal_finset_mem_lem_2 m r hr g hg k]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem aux_eq_lem_10847 (r ν b A : ℝ) (hr : 0 < r) (hA : A = max (r - ν) 0) (hb : 0 ≤ b) :
    10 * max ((5 * r + A - b) / (10 * r) - 1 / 2) 0 = max ((r - ν - b) / r) 0 := by
  have key : ∀ X : ℝ, (5 * r + X) / (10 * r) - 1 / 2 = X / (10 * r) := by
    intro X; field_simp; ring
  rcases le_total ν r with h | h
  · have hA' : A = r - ν := by rw [hA]; exact max_eq_left (by linarith)
    rw [hA', show 5 * r + (r - ν) - b = 5 * r + (r - ν - b) by ring, key]
    rcases le_total 0 (r - ν - b) with hX | hX
    · rw [max_eq_left (div_nonneg hX (by positivity)), max_eq_left (div_nonneg hX hr.le)]
      field_simp
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hX (by positivity)),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg hX hr.le)]
      norm_num
  · have hA' : A = 0 := by rw [hA]; exact max_eq_right (by linarith)
    rw [hA', show 5 * r + 0 - b = 5 * r + (-b) by ring, key,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    norm_num

theorem aux_eq_lem_15702 (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (by linarith)]
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_right (by linarith)]
    simp

theorem aux_eq_lem_2026 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l : ℕ) (hl : l ≤ r) :
    nnrealDef_111 10 (nnrealDef_143 (nnrealDef_104 r g l) (1 / 2)) = aux_sym_5972 r g l := by
  funext j k
  simp only [nnrealDef_111, nnrealDef_143, nnrealDef_104, aux_sym_5972]
  split_ifs with hj
  · apply NNReal.eq
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hb : l + j + 1 - g k ≤ 5 * r + (r - (l + j)) := by omega
    simp only [NNReal.coe_mul, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_one, Real.coe_toNNReal']
    rw [Nat.cast_sub hb]
    push_cast
    rw [aux_eq_lem_15702 r (l + j), aux_eq_lem_15702 (l + j + 1) (g k)]
    push_cast
    have := aux_eq_lem_10847 (r : ℝ) ((l : ℝ) + j) (max ((l : ℝ) + j + 1 - g k) 0) (max ((r : ℝ) - (l + j)) 0) hr'
      rfl (le_max_right _ _)
    rw [max_comm 0 ((l : ℝ) + j + 1 - g k)]
    convert this using 3 <;> ring
  · simp

end aux_sym_10207.AuxNs259
