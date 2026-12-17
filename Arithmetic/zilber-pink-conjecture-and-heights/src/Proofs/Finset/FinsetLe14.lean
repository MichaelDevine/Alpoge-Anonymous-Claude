module
public import Proofs.General.AuxLeLemmas182
public import Proofs.Measure.MeasureMatrixDetDefs6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5646
open aux_sym_9833.AuxNs4213

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem aux_le_lem_5711 (H : AuxNs4213.AuxNs327 e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.fld_2754
  have h2 : 0 < 1 / (2 * e) := by have := H.aux_sym_1729; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem aux_lem_70 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.T e x y w i = 0 :=
  (AuxNs4213.aux_eq_zero_lem_1415 H).2 i (by omega)

theorem aux_eq_zero_lem_147 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.aux_sym_10288 e x y w i = 0 := by
  unfold AuxNs4213.aux_sym_10288
  rw [aux_lem_70 H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.fld_2558.le

theorem aux_eq_zero_lem_1274 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.q e x y w n i = 0 := by
  unfold AuxNs4213.q
  rw [aux_eq_zero_lem_147 H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem aux_eq_zero_lem_213 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.p e x y w n i = 0 := by
  unfold AuxNs4213.p AuxNs4213.aux_sym_358
  rw [aux_eq_zero_lem_1274 H hi, aux_eq_zero_lem_147 H hi, aux_lem_70 H hi]
  norm_num

theorem aux_eq_zero_lem_177 (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AuxNs5789.auxDef_4841 γ e w i = 0 := by
  unfold AuxNs5789.auxDef_4841 AuxNs5789.aux_sym_8356
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem aux_eq_zero_lem_1958 (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AuxNs5789.auxDef_2225 e w i = 0 := by
  unfold AuxNs5789.auxDef_2225
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem aux_le_lem_5923 (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    AuxNs5789.auxDef_4841 γ e w (i + 1) ≤ AuxNs5789.auxDef_4841 γ e w i := by
  have h1 : AuxNs5789.aux_sym_8356 γ w (i + 1) = w i := by
    unfold AuxNs5789.aux_sym_8356
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ AuxNs5789.aux_sym_8356 γ w i := by
    unfold AuxNs5789.aux_sym_8356
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold AuxNs5789.auxDef_4841
  exact max_le_max (by linarith) le_rfl

theorem aux_le_lem_2812 (hw : Antitone w) (i : ℕ) : AuxNs5789.auxDef_2225 e w (i + 1) ≤ AuxNs5789.auxDef_2225 e w i := by
  unfold AuxNs5789.auxDef_2225
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem aux_le_lem_3768 (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AuxNs5789.auxDef_4841 γ e w i ≤ S + 1 := by
  have h1 : AuxNs5789.aux_sym_8356 γ w i ≤ S + 1 := by
    unfold AuxNs5789.aux_sym_8356
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold AuxNs5789.auxDef_4841
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem aux_le_lem_6790 (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AuxNs5789.auxDef_2225 e w i ≤ S + 1 := by
  unfold AuxNs5789.auxDef_2225
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem aux_eq_zero_lem_1723 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.aux_sym_768 e x y w i = 0 :=
  aux_eq_zero_lem_177 _ H.aux_sym_1729 H.aux_sym_954 (aux_le_lem_5711 H) hi

theorem aux_eq_zero_lem_1037 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.aux_sym_4699 e w i = 0 :=
  aux_eq_zero_lem_1958 H.aux_sym_1729 H.aux_sym_954 (aux_le_lem_5711 H) hi

theorem aux_eq_zero_lem_893 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.aux_sym_3582 e x y w n i = 0 := by
  unfold AuxNs4213.aux_sym_3582
  rw [aux_eq_zero_lem_213 H hi, aux_eq_zero_lem_1723 H hi, aux_eq_zero_lem_147 H hi]
  norm_num

theorem aux_eq_zero_lem_347 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : AuxNs4213.aux_sym_9477 e x y w n i = 0 := by
  unfold AuxNs4213.aux_sym_9477
  rw [aux_eq_zero_lem_1274 H hi, aux_eq_zero_lem_1037 H hi, aux_eq_zero_lem_147 H hi]
  norm_num

theorem aux_le_lem_1861 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    AuxNs4213.p e x y w n (i + 1) ≤ AuxNs4213.p e x y w n i :=
  (AuxNs4213.aux_le_lem_4025 H i).2.2.2.trans (AuxNs4213.aux_le_lem_4025 H i).2.1

theorem aux_lem_23822 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    AuxNs4213.q e x y w n (i + 1) ≤ AuxNs4213.q e x y w n i :=
  (AuxNs4213.aux_le_lem_4025 H (i + 1)).2.1.trans (AuxNs4213.aux_le_lem_4025 H i).2.2.2

theorem aux_lem_29178 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    AuxNs4213.auxDef_6431 e x y w n (i + 1) ≤ AuxNs4213.auxDef_6431 e x y w n i :=
  (AuxNs4213.aux_le_lem_7703 H i (by omega)).2.2.2.trans (AuxNs4213.aux_le_lem_7703 H i (by omega)).2.2.1

theorem aux_le_lem_1815 (H : AuxNs4213.AuxNs327 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    AuxNs4213.auxDef_6884 e x y w n (i + 1) ≤ AuxNs4213.auxDef_6884 e x y w n i :=
  (AuxNs4213.aux_le_lem_7703 H (i + 1) hi).2.2.1.trans (AuxNs4213.aux_le_lem_7703 H i (by omega)).2.2.2

theorem aux_le_lem_4257 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    AuxNs4213.a' e x y w n i ≤ S + 1 + n := by
  have h := AuxNs4213.aux_le_lem_4025 H i
  unfold AuxNs4213.a'
  linarith [hS i]

theorem aux_le_lem_1227 (i : ℕ) : AuxNs4213.auxDef_6431 e x y w n i ≤ AuxNs4213.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem aux_le_lem_6717 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.fld_2652 0, hS 0]

theorem aux_le_lem_7733 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.fld_2652 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem aux_le_lem_3758 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    AuxNs4213.auxDef_6431 e x y w n i ≤ S + 1 + n :=
  (aux_le_lem_1227 i).trans (aux_le_lem_4257 H hS i)

theorem aux_lem_25894 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    AuxNs4213.aux_sym_3582 e x y w n (i + 1) ≤ max (AuxNs4213.aux_sym_3582 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (AuxNs4213.aux_eq_lem_10562 H (i + 1) hi).1, ← (AuxNs4213.aux_eq_lem_10562 H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (aux_lem_29178 H hi) _) le_rfl)
  · rw [aux_eq_zero_lem_893 H hi]
    exact le_max_right _ _

theorem aux_le_lem_6392 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    AuxNs4213.aux_sym_9477 e x y w n (i + 1) ≤ max (AuxNs4213.aux_sym_9477 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (AuxNs4213.aux_eq_lem_10562 H (i + 1) hi).2, ← (AuxNs4213.aux_eq_lem_10562 H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (aux_le_lem_1815 H hi) _) le_rfl)
  · rw [aux_eq_zero_lem_347 H hi]
    exact le_max_right _ _

theorem aux_le_lem_4577 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    AuxNs4213.aux_sym_3582 e x y w n i ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (AuxNs4213.aux_eq_lem_10562 H i hi).1]
    have h1 := aux_le_lem_3758 H hS i
    unfold AuxNs4213.aux_sym_5344
    exact max_le (by linarith [H.aux_sym_1729]) (aux_le_lem_7733 H hS)
  · rw [aux_eq_zero_lem_893 H hi]
    exact aux_le_lem_7733 H hS

theorem aux_le_lem_7857 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    AuxNs4213.aux_sym_9477 e x y w n i ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (AuxNs4213.aux_eq_lem_10562 H i hi).2]
    have h1 := aux_le_lem_3758 H hS i
    have h2 := (AuxNs4213.aux_le_lem_7703 H i hi).2.2.1
    unfold AuxNs4213.aux_sym_5344
    exact max_le (by linarith [H.aux_sym_1729]) (aux_le_lem_7733 H hS)
  · rw [aux_eq_zero_lem_347 H hi]
    exact aux_le_lem_7733 H hS

theorem aux_le_lem_5275 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then AuxNs4213.auxDef_6431 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then AuxNs4213.auxDef_6431 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [aux_lem_29178 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem aux_le_lem_4796 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then AuxNs4213.auxDef_6884 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then AuxNs4213.auxDef_6884 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [aux_le_lem_1815 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem aux_lem_24899 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then AuxNs4213.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then AuxNs4213.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold AuxNs4213.c'
    exact le_max_of_le_left (by linarith [aux_le_lem_1861 H i, H.aux_sym_524 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem aux_le_lem_5935 (H : AuxNs4213.AuxNs327 e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then AuxNs4213.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then AuxNs4213.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold AuxNs4213.a'
    exact le_max_of_le_left (by linarith [aux_lem_23822 H i, H.aux_sym_524 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem aux_le_lem_9764 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then AuxNs4213.auxDef_6431 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  split_ifs with hi
  · linarith [aux_le_lem_3758 H hS i]
  · exact aux_le_lem_7733 H hS

theorem aux_le_lem_4195 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then AuxNs4213.auxDef_6884 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  split_ifs with hi
  · linarith [aux_le_lem_3758 H hS i, (AuxNs4213.aux_le_lem_7703 H i hi).2.2.1]
  · exact aux_le_lem_7733 H hS

theorem aux_sym_1813 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then AuxNs4213.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  split_ifs with hi
  · unfold AuxNs4213.c'
    linarith [hS i, (AuxNs4213.aux_le_lem_4025 H i).2.2.1]
  · exact aux_le_lem_7733 H hS

theorem aux_sym_3161 (H : AuxNs4213.AuxNs327 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then AuxNs4213.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := aux_le_lem_6717 H hS
  split_ifs with hi
  · exact aux_le_lem_4257 H hS i
  · exact aux_le_lem_7733 H hS

end Point

end aux_sym_9833.AuxNs5646
