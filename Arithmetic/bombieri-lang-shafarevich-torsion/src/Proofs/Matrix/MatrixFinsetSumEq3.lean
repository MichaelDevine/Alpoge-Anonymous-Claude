module
public import Proofs.MvPolynomial.MvpolyMatrixComplex26

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g : ℕ}

private lemma sum_eq_of_matrix_lem_8 (Y : Matrix (Fin g) (Fin g) ℝ) (x y : Fin g → ℝ) :
    x ⬝ᵥ Y *ᵥ y = ∑ i, ∑ j, x i * Y i j * y j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private lemma eq_of_matrix_lem_710 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (x y : Fin g → ℝ) : y ⬝ᵥ Y *ᵥ x = x ⬝ᵥ Y *ᵥ y := by
  rw [sum_eq_of_matrix_lem_8, sum_eq_of_matrix_lem_8, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hY.apply i j]
  ring

private lemma of_matrix_lem_11 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (w v : Fin g → ℝ) (N : ℝ) :
    (w + N • v) ⬝ᵥ Y *ᵥ (w + N • v) - w ⬝ᵥ Y *ᵥ w =
      2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
  have hc := eq_of_matrix_lem_710 hY w v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at hc ⊢
  rw [hc]
  ring

private lemma aux_le_lem_9437 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]

private lemma AuxNs1845.le_of_matrix_lem_107 {c C : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : AuxNs1845 c C Y) (i : Fin g) : 0 ≤ C := by
  obtain ⟨-, hoff, -, hdiag⟩ := hY
  have h := hoff i i
  rw [min_self] at h
  by_contra hC'
  have hC := not_le.mp hC'
  have := mul_neg_of_neg_of_pos hC (lt_of_lt_of_le hc (hdiag i))
  linarith [abs_nonneg (Y i i)]

private lemma aux_le_lem_2099 {c C R : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : AuxNs1845 c C Y) (w : Fin g → ℝ) (hw : ∀ i, |w i| ≤ R) (k : Fin g → ℤ) :
    |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤
      g * R * C * (((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c) := by
  obtain ⟨hsymm, hoff, aux_sym_4336, hdiag⟩ := hY
  have hY : AuxNs1845 c C Y := ⟨hsymm, hoff, aux_sym_4336, hdiag⟩
  set S := ∑ j, Y j j * (k j : ℝ) ^ 2 with hS
  have h_step_12338 : ∀ i j, |w i * Y i j * (k j : ℝ)| ≤ R * C * (Y j j * (k j : ℝ) ^ 2) := by
    intro i j
    have hR : 0 ≤ R := (abs_nonneg _).trans (hw i)
    have hC : 0 ≤ C := hY.le_of_matrix_lem_107 hc i
    have h_step_32427 : 0 ≤ Y j j := hc.le.trans (hdiag j)
    have h_step_18213 : |Y i j| ≤ C * Y j j :=
      (hoff i j).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
    rw [abs_mul, abs_mul]
    calc |w i| * |Y i j| * |(k j : ℝ)| ≤ R * (C * Y j j) * (k j : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul (hw i) h_step_18213 (abs_nonneg _) hR) (aux_le_lem_9437 (k j))
            (abs_nonneg _) (mul_nonneg hR (mul_nonneg hC h_step_32427))
      _ = R * C * (Y j j * (k j : ℝ) ^ 2) := by ring
  have hsum : |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤ g * R * C * S := by
    rw [sum_eq_of_matrix_lem_8]
    calc |∑ i, ∑ j, w i * Y i j * (k j : ℝ)|
        ≤ ∑ i, |∑ j, w i * Y i j * (k j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * Y i j * (k j : ℝ)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin g, ∑ j, R * C * (Y j j * (k j : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_step_12338 i j
      _ = g * R * C * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS,
            ← Finset.mul_sum]
          ring
  have h_step_36023 : 0 ≤ (g : ℝ) * R * C := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · simp [hg]
    · have i : Fin g := ⟨0, hg⟩
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hw i)))
        (hY.le_of_matrix_lem_107 hc i)
  have h_step_49971 : S ≤ ((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact aux_sym_4336 _
  exact hsum.trans (mul_le_mul_of_nonneg_left h_step_49971 h_step_36023)

public theorem aux_lem_18859 : matrixSumDef_17 := by
  intro g c C R N Y w k hc hN hY hw
  set v : Fin g → ℝ := fun i => (k i : ℝ) with aux_sym_6589
  have hshift : auxDef_5455 w N k = w + N • v := by
    funext i
    simp [auxDef_5455, aux_sym_6589]
  refine ⟨?_, ?_⟩
  · rw [hshift, of_matrix_lem_11 hY.1]
    have h_step_9400 := aux_le_lem_2099 hc hY w hw k
    have aux_sym_8976 := neg_abs_le (w ⬝ᵥ Y *ᵥ v)
    have h : 0 ≤ N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c)) :=
      mul_nonneg hN (by linarith)
    have e : N * (N - 2 * g * C * R / c) * (v ⬝ᵥ Y *ᵥ v) =
        2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) -
          2 * (N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c))) := by
      field_simp
      ring
    linarith
  · obtain ⟨-, -, aux_sym_4336, hdiag⟩ := hY
    calc c ^ 2 * ∑ i, (k i : ℝ) ^ 2 = c * ∑ i, c * v i ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [aux_sym_6589]
          ring
      _ ≤ c * ∑ i, Y i i * v i ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)) hc.le
      _ ≤ v ⬝ᵥ Y *ᵥ v := aux_sym_4336 v

end aux_sym_5167.aux_sym_6953
