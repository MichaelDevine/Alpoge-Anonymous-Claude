module
public import Proofs.NumberField.NumberFieldPolyFinrank12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_26403 {A : ℕ → ℕ → ℕ → ℕ} {aux_sym_9065 : ℕ → ℕ} (h_step_10213 : numberFieldFinrankLogDef_106 A) (h_step_16022 : numberFieldFinrankDef_6 aux_sym_9065)
    (h_step_36498 : numberFieldPolyLogDef_7) (h_step_46992 : numberFieldDef_11) (h_step_51502 : logDef_141) (hB : numberFieldDef_204) :
    auxDef_13679 (auxDef_10265 A aux_sym_9065) := by
  intro n e d K _ _ hd α P hnd aux_sym_8921 k hsum hsome
  obtain ⟨hα0, aux_sym_5102⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, h_step_2030⟩ := h_step_10213 K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have aux_sym_2439 : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have aux_sym_8976 := h_step_16022 K d hd (α i / α j) aux_sym_2439 (aux_sym_5102 i j hij)
  have aux_sym_6142 : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have aux_sym_8910 : |(k : ℝ)| ≤ (aux_sym_9065 d : ℝ) * (|(k : ℝ)| * aux_sym_9179 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left aux_sym_8976 aux_sym_6142
    linarith
  obtain ⟨h_step_37854, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [logDef_125] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ aux_sym_9179 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set aux_sym_6097 : ℝ := Real.log (|(k : ℝ)| + 1) with h_step_48636
  have h_step_23600 : 0 ≤ aux_sym_6097 := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_27029 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have h_step_12338 : ∀ l, aux_sym_9179 ![(P l).eval (k : K)] + aux_sym_9179 ![α l] ≤
      aux_sym_9179 (fun j : Fin (e + 1) => (P l).coeff j) + aux_sym_9179 α + e * aux_sym_6097 + e := by
    intro l
    have h1 := h_step_36498 K e (P l) (aux_sym_8921 l) k
    have h2 := h_step_46992 K n α l
    linarith
  have h_step_18220 : ∑ l, (aux_sym_9179 ![(P l).eval (k : K)] + aux_sym_9179 ![α l]) ≤
      aux_sym_6448 e α P + n * aux_sym_9179 α + n * e * aux_sym_6097 + n * e := by
    calc ∑ l, (aux_sym_9179 ![(P l).eval (k : K)] + aux_sym_9179 ![α l])
        ≤ ∑ l : Fin n, (aux_sym_9179 (fun j : Fin (e + 1) => (P l).coeff j) + aux_sym_9179 α + e * aux_sym_6097 + e) :=
          Finset.sum_le_sum fun l _ => h_step_12338 l
      _ = (∑ l : Fin n, aux_sym_9179 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (aux_sym_9179 α + e * aux_sym_6097 + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ aux_sym_6448 e α P + n * aux_sym_9179 α + n * e * aux_sym_6097 + n * e := by simp only [aux_sym_6448]; nlinarith
  set X : ℝ := 1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)| with hX
  have h_step_3180 : 0 ≤ aux_sym_6448 e α P := by
    simp only [aux_sym_6448]; exact add_nonneg h_step_37854 (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with aux_sym_514
  have h_step_33191 : 0 ≤ c2 := by positivity
  set am : ℝ := (finsetDef_100 A n d : ℝ) with ham
  have h_step_37982 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with aux_sym_9197
  set aux_sym_2246 : ℝ := c2 * n * e with aux_sym_2752
  have h_step_32845 : 0 ≤ aux_sym_2246 := by positivity
  have h_step_22508 : aux_sym_9179 α ≤ aux_sym_6448 e α P := by
    simp only [aux_sym_6448]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * aux_sym_9179 ![α i / α j] ≤ C1 * X + aux_sym_2246 * aux_sym_6097 := by
    refine h_step_2030.trans ?_
    have h1 : c2 * ∑ l, (aux_sym_9179 ![(P l).eval (k : K)] + aux_sym_9179 ![α l]) ≤
        c2 * (aux_sym_6448 e α P + n * aux_sym_9179 α + n * e * aux_sym_6097 + n * e) := mul_le_mul_of_nonneg_left h_step_18220 h_step_33191
    have h2 : (n : ℝ) * aux_sym_9179 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) aux_sym_1930
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : aux_sym_6448 e α P + n * aux_sym_9179 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (aux_sym_6448 e α P + n * aux_sym_9179 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 h_step_33191
    have aux_sym_10106 : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) h_step_37982
    have e1 : c2 * (aux_sym_6448 e α P + n * aux_sym_9179 α + n * e * aux_sym_6097 + n * e) =
        c2 * (aux_sym_6448 e α P + n * aux_sym_9179 α + n * e) + c2 * n * e * aux_sym_6097 := by ring
    have e2 : C1 * X + aux_sym_2246 * aux_sym_6097 = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * aux_sym_6097 := by
      rw [aux_sym_9197, aux_sym_2752]; ring
    rw [e2]
    linarith
  have h_step_21166 : (0 : ℝ) ≤ aux_sym_9065 d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (aux_sym_9065 d : ℝ) * C1 * X + ((aux_sym_9065 d : ℝ) * aux_sym_2246) * aux_sym_6097 := by
    have := mul_le_mul_of_nonneg_left hbound h_step_21166
    have aux_sym_7858 : (aux_sym_9065 d : ℝ) * (C1 * X + aux_sym_2246 * aux_sym_6097) = (aux_sym_9065 d : ℝ) * C1 * X + ((aux_sym_9065 d : ℝ) * aux_sym_2246) * aux_sym_6097 := by ring
    linarith
  have habs := h_step_51502 |(k : ℝ)| ((aux_sym_9065 d : ℝ) * C1 * X) ((aux_sym_9065 d : ℝ) * aux_sym_2246) aux_sym_6142 (by positivity) hfin
  have hcast : (auxDef_10265 A aux_sym_9065 n e d : ℝ) = 2 * (aux_sym_9065 d : ℝ) * C1 + ((aux_sym_9065 d : ℝ) * aux_sym_2246) ^ 2 := by
    simp only [auxDef_10265, aux_sym_9197, aux_sym_2752, aux_sym_514, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((aux_sym_9065 d : ℝ) * aux_sym_2246) ^ 2 ≤ ((aux_sym_9065 d : ℝ) * aux_sym_2246) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have aux_sym_755 : (2 * (aux_sym_9065 d : ℝ) * C1 + ((aux_sym_9065 d : ℝ) * aux_sym_2246) ^ 2) * X =
      2 * ((aux_sym_9065 d : ℝ) * C1 * X) + ((aux_sym_9065 d : ℝ) * aux_sym_2246) ^ 2 * X := by ring
  rw [aux_sym_755]
  linarith

end aux_sym_5167.AuxNs191.AuxNs380
