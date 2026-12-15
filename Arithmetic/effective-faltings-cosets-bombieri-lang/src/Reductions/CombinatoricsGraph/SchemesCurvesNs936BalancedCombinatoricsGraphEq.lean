import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.MatrixLinear.SchemesCurvesNs936CharZeroSum118

namespace SchemesCurvesNs936

theorem combinatorics_graph_eq_lem_3964 (m : ℕ) (c c' : ℕ → ℕ) (h : ∀ j, c' j ≤ c j) :
    sumDef_118 m (fun j => c j - c' j) = sumDef_118 m c - sumDef_118 m c' := by
  have h2 : (fun j => (c j - c' j) + c' j) = c := funext fun j => Nat.sub_add_cancel (h j)
  have key : sumDef_118 m (fun j => c j - c' j) + sumDef_118 m c' = sumDef_118 m c := by
    rw [← matrix_linear_eq_lem_340 m (fun j => c j - c' j) c', h2]
  omega

private theorem combinatorics_graph_eq_lem_822 (m j q : ℕ) (hj : j ∈ Finset.range m) :
    sumDef_118 m (fun i => if i = j then q else 0) = (m - j) * q := by
  simp only [sum_mem_lem_1828]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hcon
    exact absurd hj hcon

theorem combinatorics_graph_le_lem_2042 (m L r : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (c : ℕ → ℕ)
    (hc : r * L + (m - 1) * L ≤ sumDef_118 m c) :
    ∃ c' : ℕ → ℕ, (∀ j, c' j ≤ c j) ∧ sumDef_118 m c' = r * L := by
  induction r generalizing c with
  | zero =>
      refine ⟨fun _ => 0, fun i => Nat.zero_le _, ?_⟩
      simp [sum_mem_lem_1828]
  | succ r ih =>
      have h_eq_hyp_5340 : 0 < sumDef_118 m c :=
        lt_of_lt_of_le (mul_pos (Nat.succ_pos r) hL) (le_trans (Nat.le_add_right _ _) hc)
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at h_eq_hyp_5340
          simp [sum_mem_lem_1828] at h_eq_hyp_5340
        · exact h0
      have h_lt_hyp_516 : ∀ a b : ℕ, a < b → a ≤ b - 1 := by
        intro a b h
        omega
      have hex : ∃ j ∈ Finset.range m, L ≤ (m - j) * c j := by
        by_contra hcon
        push Not at hcon
        have h1 : sumDef_118 m c ≤ ∑ _x ∈ Finset.range m, (L - 1) := by
          rw [sum_mem_lem_1828]
          refine Finset.sum_le_sum ?_
          intro i hi
          exact h_lt_hyp_516 _ _ (hcon i hi)
        have h2 : ∑ _x ∈ Finset.range m, (L - 1) = m * (L - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [h2] at h1
        have hA : m * (L - 1) + m = m * L := by
          have h' : L - 1 + 1 = L := Nat.sub_add_cancel hL
          calc m * (L - 1) + m = m * (L - 1 + 1) := by ring
            _ = m * L := by rw [h']
        have hB : (m - 1) * L + L = m * L := by
          have h' : m - 1 + 1 = m := Nat.sub_add_cancel hm
          calc (m - 1) * L + L = (m - 1 + 1) * L := by ring
            _ = m * L := by rw [h']
        have hC : L ≤ (r + 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (r + 1) * L := Nat.mul_le_mul (by omega) (le_refl L)
        have key : ∀ X Y Z W mm matrixDef_200 : ℕ,
            X + Y ≤ Z → Z + mm = W → Y + matrixDef_200 = W → matrixDef_200 ≤ X → 1 ≤ mm → False := by
          intro X Y Z W mm matrixDef_200 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
          omega
        exact key ((r + 1) * L) ((m - 1) * L) (m * (L - 1)) (m * L) m L
          (le_trans hc h1) hA hB hC hm
      obtain ⟨j, h_mem_hyp_3070, h_lt_hyp_4⟩ := hex
      have hjm : j < m := Finset.mem_range.mp h_mem_hyp_3070
      have hw0 : 0 < m - j := Nat.sub_pos_of_lt hjm
      have hw1 : 1 ≤ m - j := hw0
      obtain ⟨q, hq⟩ := hdvd (m - j) hw1 (Nat.sub_le m j)
      have hqc : q ≤ c j := by
        refine Nat.le_of_mul_le_mul_left ?_ hw0
        rw [← hq]
        exact h_lt_hyp_4
      have h_step_hyp_20508 : ∀ i, (if i = j then q else 0) ≤ c i := by
        intro i
        by_cases hij : i = j
        · rw [if_pos hij, hij]
          exact hqc
        · rw [if_neg hij]
          exact Nat.zero_le _
      have hu : sumDef_118 m (fun i => if i = j then q else 0) = L := by
        rw [combinatorics_graph_eq_lem_822 m j q h_mem_hyp_3070]
        exact hq.symm
      have hd : sumDef_118 m (fun i => c i - (if i = j then q else 0)) = sumDef_118 m c - L := by
        have h := combinatorics_graph_eq_lem_3964 m c (fun i => if i = j then q else 0) h_step_hyp_20508
        rw [hu] at h
        exact h
      have norm_le_lem_26 : r * L + L + (m - 1) * L ≤ sumDef_118 m c := by
        calc r * L + L + (m - 1) * L = (r + 1) * L + (m - 1) * L := by ring
          _ ≤ sumDef_118 m c := hc
      have hc' : r * L + (m - 1) * L
          ≤ sumDef_118 m (fun i => c i - (if i = j then q else 0)) := by
        rw [hd]
        have h_eq_hyp_32 : ∀ A B C W : ℕ, A + C + B ≤ W → A + B ≤ W - C := by
          intro A B C W h
          omega
        exact h_eq_hyp_32 _ _ _ _ norm_le_lem_26
      obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := ih (fun i => c i - (if i = j then q else 0)) hc'
      refine ⟨fun i => e i + (if i = j then q else 0), ?_, ?_⟩
      · intro i
        have h1 : e i ≤ c i - (if i = j then q else 0) := he1 i
        have h2 : (if i = j then q else 0) ≤ c i := h_step_hyp_20508 i
        show e i + (if i = j then q else 0) ≤ c i
        by_cases hij : i = j
        · rw [if_pos hij] at h1 h2 ⊢
          omega
        · rw [if_neg hij] at h1 h2 ⊢
          omega
      · have hsplit : sumDef_118 m (fun i => e i + (if i = j then q else 0))
            = sumDef_118 m e + sumDef_118 m (fun i => if i = j then q else 0) :=
          matrix_linear_eq_lem_340 m e (fun i => if i = j then q else 0)
        rw [hsplit, matrix_linear_eq_lem_6442, hu]
        ring

section Balanced

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem combinatorics_graph_le_of_ideal_lem_2 (J : Ideal S) (m a n : ℕ) :
    IsIdealIdealLePred k J m a ^ n ≤ IsIdealIdealLePred k J m (n * a) := by
  induction n with
  | zero => simp [ideal_le_lem_100]
  | succ n ih =>
      calc IsIdealIdealLePred k J m a ^ (n + 1)
          = IsIdealIdealLePred k J m a ^ n * IsIdealIdealLePred k J m a := pow_succ _ _
        _ ≤ IsIdealIdealLePred k J m (n * a) * IsIdealIdealLePred k J m a := Ideal.mul_mono ih le_rfl
        _ ≤ IsIdealIdealLePred k J m (n * a + a) := matrix_linear_le_of_ideal_lem_46 k J m _ _
        _ = IsIdealIdealLePred k J m ((n + 1) * a) := by
            rw [(by ring : n * a + a = (n + 1) * a)]

theorem combinatorics_graph_eq_of_ideal_lem_4 (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r t : ℕ) (ht : (m - 1) * L ≤ t) :
    IsIdealIdealLePred k J m (r * L) * IsIdealIdealLePred k J m t = IsIdealIdealLePred k J m (r * L + t) := by
  refine le_antisymm (matrix_linear_le_of_ideal_lem_46 k J m _ _) ?_
  rw [matrix_linear_le_of_ideal_lem_44]
  intro c hc
  have norm_le_lem_26 : r * L + (m - 1) * L ≤ sumDef_118 m c :=
    le_trans (Nat.add_le_add_left ht (r * L)) hc
  obtain ⟨c', h_step_hyp_47724, h_le_hyp_552⟩ := combinatorics_graph_le_lem_2042 m L r hL hdvd c norm_le_lem_26
  have h2 : (fun j => c' j + (c j - c' j)) = c := funext fun j => Nat.add_sub_cancel' (h_step_hyp_47724 j)
  have hsplit : idealProdIdealDef k J m c' * idealProdIdealDef k J m (fun j => c j - c' j)
      = idealProdIdealDef k J m c := by
    rw [matrix_linear_eq_of_ideal_lem_38 k J m c' (fun j => c j - c' j), h2]
  rw [← hsplit]
  refine Ideal.mul_mono ?_ ?_
  · exact matrix_linear_le_of_ideal_lem_16 k J m (r * L) c' (le_of_eq h_le_hyp_552.symm)
  · refine matrix_linear_le_of_ideal_lem_16 k J m t _ ?_
    rw [combinatorics_graph_eq_lem_3964 m c c' h_step_hyp_47724, h_le_hyp_552]
    have h_eq_hyp_32 : ∀ A B W : ℕ, A + B ≤ W → B ≤ W - A := by
      intro A B W h
      omega
    exact h_eq_hyp_32 (r * L) t (sumDef_118 m c) hc

theorem combinatorics_graph_eq_of_ideal_lem_2 (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (j : ℕ) (hj : 1 ≤ j) :
    IsIdealIdealLePred k J m (r * L) ^ j = IsIdealIdealLePred k J m (j * (r * L)) := by
  induction j with
  | zero => exact absurd hj (by omega)
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · have hn1 : 1 ≤ n := hn
        have ihn := ih hn1
        have hmt : (m - 1) * L ≤ n * (r * L) := by
          calc (m - 1) * L ≤ r * L := Nat.mul_le_mul hr (le_refl L)
            _ = 1 * (r * L) := (one_mul _).symm
            _ ≤ n * (r * L) := Nat.mul_le_mul hn1 (le_refl (r * L))
        calc IsIdealIdealLePred k J m (r * L) ^ (n + 1)
            = IsIdealIdealLePred k J m (r * L) ^ n * IsIdealIdealLePred k J m (r * L) := pow_succ _ _
          _ = IsIdealIdealLePred k J m (n * (r * L)) * IsIdealIdealLePred k J m (r * L) := by rw [ihn]
          _ = IsIdealIdealLePred k J m (r * L) * IsIdealIdealLePred k J m (n * (r * L)) := mul_comm _ _
          _ = IsIdealIdealLePred k J m (r * L + n * (r * L)) :=
              combinatorics_graph_eq_of_ideal_lem_4 k J m L hL hdvd r (n * (r * L)) hmt
          _ = IsIdealIdealLePred k J m ((n + 1) * (r * L)) := by
              rw [(by ring : r * L + n * (r * L) = (n + 1) * (r * L))]

theorem combinatorics_graph_le_of_ideal_lem (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (i : ℕ) (hi : i < r * L) :
    idealAbsDef_12 k i (IsIdealIdealLePred k J m (r * L)) ^ (r * L) ≤
      IsIdealIdealLePred k J m (r * L) ^ (r * L - i) := by
  have hi' : 1 ≤ r * L - i := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hi)
  calc idealAbsDef_12 k i (IsIdealIdealLePred k J m (r * L)) ^ (r * L)
      ≤ IsIdealIdealLePred k J m (r * L - i) ^ (r * L) :=
        Ideal.pow_right_mono (matrix_linear_le_of_ideal_lem_72 k J m (r * L) i) (r * L)
    _ ≤ IsIdealIdealLePred k J m (r * L * (r * L - i)) := combinatorics_graph_le_of_ideal_lem_2 k J m (r * L - i) (r * L)
    _ = IsIdealIdealLePred k J m ((r * L - i) * (r * L)) := by
        rw [Nat.mul_comm (r * L) (r * L - i)]
    _ = IsIdealIdealLePred k J m (r * L) ^ (r * L - i) :=
        (combinatorics_graph_eq_of_ideal_lem_2 k J m L hL hdvd r hr (r * L - i) hi').symm

end Balanced

end SchemesCurvesNs936
