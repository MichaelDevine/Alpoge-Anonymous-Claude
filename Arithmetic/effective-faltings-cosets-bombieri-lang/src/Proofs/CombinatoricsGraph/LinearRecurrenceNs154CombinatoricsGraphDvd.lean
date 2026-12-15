module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

private theorem combinatorics_graph_dvd_lem_20 (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem card_abs_mem_lem (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = abelianHeightsDef_528 f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (combinatorics_graph_dvd_lem_20 f n), abelianHeightsDef_528,
    Nat.count_eq_card_filter_range]

private theorem combinatorics_graph_eq_lem_4286 (f : ℤ[X]) (n X : ℕ) :
    cardAbsDef_4 f n (X + n) = cardAbsDef_4 f n X + abelianHeightsDef_528 f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [cardAbsDef_4, cardAbsDef_4, hI, hI, ← card_abs_mem_lem f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem combinatorics_graph_eq_lem_4184 (f : ℤ[X]) (n Q R : ℕ) :
    cardAbsDef_4 f n (n * Q + R) = Q * abelianHeightsDef_528 f n + cardAbsDef_4 f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, combinatorics_graph_eq_lem_4286, ih]
    ring

private theorem combinatorics_graph_le_lem_1564 (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : cardAbsDef_4 f n X ≤ abelianHeightsDef_528 f n := by
  have h := combinatorics_graph_eq_lem_4184 f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : cardAbsDef_4 f n 0 = 0 := by simp [cardAbsDef_4]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem combinatorics_graph_eq_lem_2204 : IsAbsLePred88 := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := combinatorics_graph_le_lem_1564 f n R hR
  have hc : cardAbsDef_4 f n X = Q * abelianHeightsDef_528 f n + cardAbsDef_4 f n R := by
    rw [hX]; exact combinatorics_graph_eq_lem_4184 f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_hyp_62182 : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * abelianHeightsDef_528 f n / n = Q * abelianHeightsDef_528 f n + R * abelianHeightsDef_528 f n / n := by
    rw [h_step_hyp_62182]; field_simp
  have hρ : (0 : ℝ) ≤ abelianHeightsDef_528 f n := by positivity
  have h_le_hyp_3060 : (R : ℝ) * abelianHeightsDef_528 f n / n ≤ abelianHeightsDef_528 f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have h_step_hyp_14068 : (0 : ℝ) ≤ R * abelianHeightsDef_528 f n / n := by positivity
  have hD' : (cardAbsDef_4 f n R : ℝ) ≤ abelianHeightsDef_528 f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (cardAbsDef_4 f n R) : (0 : ℝ) ≤ _)]

end Arithmetic2.LinearRecurrenceNs154
