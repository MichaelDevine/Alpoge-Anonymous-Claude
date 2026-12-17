module

public import Proofs.NumberField.NumberFieldFinrankLog29
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Real aux_sym_4157 Height AuxNs3019.AuxNs1254 AuxNs3019.AuxNs2440

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma aux_sym_5330 (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (log_le_lem_657 x y).trans (by linarith [log_two_lt_d9])

private lemma sum_le_lem_358 (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * aux_sym_7000 f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ aux_sym_5330 _ _
    _ = 2 * M * aux_sym_7000 f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          aux_sym_7000, ← Finset.mul_sum]
        ring

private lemma sum_le_lem_414 (e e' : Fin M → K) :
    ∑ j, ht (auxDef_2665 e e' j) ≤
      (2 * M + 1) * (aux_sym_7000 e + aux_sym_7000 e') + 2 * M ^ 2 := by
  simp only [auxDef_2665, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := sum_le_lem_358 e
  have h' := sum_le_lem_358 e'
  simp only [aux_sym_7000] at h h' ⊢
  linarith

private lemma sum_le_lem_94 (e : Fin M → K) (x : K) :
    ∑ l, ht (auxDef_10120 e x l) ≤ (M + 1) * ht x + aux_sym_7000 e + M := by
  simp only [auxDef_10120, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact aux_sym_5330 _ _
    _ = (M + 1) * ht x + aux_sym_7000 e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, aux_sym_7000]
        ring

private lemma log_le_lem_384 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem aux_lem_12937 : auxDef_13935 := by
  intro h_step_23817 h_step_41736 G M t hM hG K _ _ e e' T hK he aux_sym_7719 hT
  have h_step_56129 : 2 * M ^ 2 + 3 * M + 2 ≤ aux_sym_8316 M t := Nat.le_add_left _ _
  obtain ⟨x, h_step_14262, hx, hS⟩ :=
    h_step_23817 G (aux_sym_8316 M t) M K e e' T hG h_step_56129 (by rw [hK]; omega) hT
  refine ⟨x, h_step_14262, hx, ?_⟩
  have hE := h_step_41736 M K e e' x _ hM he aux_sym_7719 hx hS
  have aux_sym_5417 : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [aux_sym_5417, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := sum_le_lem_414 e e'
  have hQ := sum_le_lem_94 e x
  set S := ht x + aux_sym_7000 e + aux_sym_7000 e'
  set A := ∑ j, ht (auxDef_2665 e e' j) + ∑ l, ht (auxDef_10120 e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := log_le_lem_384
  have hS0 : 0 ≤ S := by
    have := aux_sym_6339 x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ aux_sym_6339 (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ aux_sym_6339 (e' a)
    simp only [S, aux_sym_7000]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := aux_sym_6339 x
    have : 0 ≤ aux_sym_7000 e' := Finset.sum_nonneg fun a _ ↦ aux_sym_6339 (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (aux_sym_8316 M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [aux_sym_8316]
  have aux_sym_799 : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < aux_sym_8316 M t + 1 := by positivity
  have h1 : A / (aux_sym_8316 M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (aux_sym_8316 M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (aux_sym_8316 M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL aux_sym_799 (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((aux_sym_8316 M t : ℝ) + 1) * (2 * ∑ j, ht (auxDef_2665 e e' j) +
      2 * ∑ l, ht (auxDef_10120 e x l)) = 2 * (A / (aux_sym_8316 M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + aux_sym_7000 e + aux_sym_7000 e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have h_step_2695 : (0 : ℝ) ≤ G (aux_sym_8316 M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL aux_sym_799.le
  rw [hgoal]
  push_cast
  linarith

end AuxNs3019.AuxNs4487
