module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8
public import Proofs.Matrix.MatrixComplexNorm11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

def aux_sym_10374.erase {g' M : ℕ} (j : Fin (g' + 1)) (a : aux_sym_10374 (g' + 1) M) : aux_sym_10374 g' M :=
  (a.1 ∘ j.succAbove, a.2 ∘ j.succAbove)

def matrix_complex_aux {g' : ℕ} (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) :
    Matrix (Fin g') (Fin g') ℂ :=
  τ.submatrix j.succAbove j.succAbove

def matrixComplexDef_51 {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ)
    (a : aux_sym_10374 (g' + 1) M) : ℂ :=
  if (a.1 j : ℕ) = 0 then matrixComplexDef_138 M (matrix_complex_aux j τ) (a.erase j) else 0

private theorem of_matrix_lem_193 {g' : ℕ} (j : Fin (g' + 1))
    (Y : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℝ) (x : Fin g' → ℝ) :
    (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) =
      x ⬝ᵥ Y.submatrix j.succAbove j.succAbove *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_succAbove _ j]

theorem AuxNs1503.matrix_complex_aux {g' : ℕ} {c : ℝ} {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : AuxNs1503 c τ) (j : Fin (g' + 1)) : AuxNs1503 c (matrix_complex_aux j τ) := by
  obtain ⟨⟨hsym, hpos⟩, hq, hd, ho⟩ := hτ
  have aux_sym_5060 : (aux_sym_5167.aux_sym_6953.matrix_complex_aux j τ).map Complex.im =
      (τ.map Complex.im).submatrix j.succAbove j.succAbove := rfl
  refine ⟨⟨hsym.submatrix _, ?_⟩, fun x => ?_, fun i => hd _, fun i k => ho _ _⟩
  · rw [aux_sym_5060]
    exact hpos.submatrix Fin.succAbove_right_injective
  · have h := hq (Fin.insertNth j 0 x)
    rw [aux_sym_5060, ← of_matrix_lem_193]
    refine le_of_eq_of_le ?_ h
    simp [Fin.sum_univ_succAbove _ j, aux_sym_5167.aux_sym_6953.matrix_complex_aux]

private theorem sum_eq_of_matrix_complex_lem {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : aux_sym_10374 g M) :
    matrixComplexDef_138 M τ a = ∑' n : Fin g → ℤ, aux_sym_8395 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) := by
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6, matrixComplexMultisetDef_5]
  refine tsum_congr fun n => ?_
  simp [auxDef_3497]

private theorem aux_lem_21798 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (a : aux_sym_10374 g M) :
    Summable fun n : Fin g → ℤ => ‖aux_sym_8395 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M)‖ := by
  refine (norm_of_matrix_complex_lem_3 0 hτ (fun k => ((a.1 k : ℕ) : ℝ) / M)
    (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))).congr fun n => ?_
  simp [auxDef_3497]

private theorem complex_norm_eq_of_matrix_lem_7 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖aux_sym_8395 τ (fun k => (b k : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [complex_norm_of_matrix_lem_5]
  simp [Complex.ofReal_im]

private theorem eq_of_matrix_complex_lem_87 {g' : ℕ} (j : Fin (g' + 1))
    (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) (z : Fin (g' + 1) → ℂ) {u : Fin (g' + 1) → ℝ}
    (hu : u j = 0) : aux_sym_8395 τ z u = aux_sym_8395 (matrix_complex_aux j τ) (z ∘ j.succAbove) (u ∘ j.succAbove) := by
  simp [aux_sym_8395, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, hu, matrix_complex_aux]

private theorem exp_sum_lem_5 {g : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-δ * ∑ k, ((n k : ℝ) + A k) ^ 2) := by
  refine (exp_sum_of_multiset_lem 0 hδ one_ne_zero 0 A).congr fun n => ?_
  have h : ∑ k, (A k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp

private theorem complex_norm_le_of_matrix_lem_2 {g M : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1503 c τ) (b u : Fin g → ℝ) (j : Fin g) (hj : 1 / (M : ℝ) ≤ |u j|) :
    ‖aux_sym_8395 τ (fun k => (b k : ℂ)) u‖ ≤
      Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) *
        Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, u k ^ 2) := by
  rw [complex_norm_eq_of_matrix_lem_7, ← Real.exp_add, Real.exp_le_exp]
  have hY := hτ.2.1 u
  have hd := hτ.2.2.1
  have hpi := Real.pi_pos
  have h_step_32427 : 0 ≤ (τ j j).im := hc.le.trans (hd j)
  have h1 : (τ j j).im * u j ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 :=
    Finset.single_le_sum (f := fun k => (τ k k).im * u k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hd k)) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : c * ∑ k, u k ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h3 : 1 / (M : ℝ) ^ 2 ≤ u j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    simpa [div_pow, sq_abs] using this
  have h4 : (τ j j).im / M ^ 2 ≤ (τ j j).im * u j ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 h_step_32427
  have hpc : 0 ≤ Real.pi * c / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hY hpi.le
  have e2 := mul_le_mul_of_nonneg_left (h4.trans h1) hpc
  have aux_sym_7858 := mul_le_mul_of_nonneg_left h2 hpc
  have hrw : -(Real.pi * c / 2) * (τ j j).im / (M : ℝ) ^ 2 =
      -((Real.pi * c / 2) * ((τ j j).im / M ^ 2)) := by ring
  rw [hrw]
  nlinarith

private theorem norm_sum_le_of_complex_lem_2 {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} (hG : Summable G) (E : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ E * G n) : ‖∑' n, F n‖ ≤ E * ∑' n, G n := by
  have hs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hF (hG.mul_left E)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, E * G n := hs.tsum_le_tsum hF (hG.mul_left E)
    _ = E * ∑' n, G n := tsum_mul_left

private theorem aux_le_lem_6604 {M a : ℕ} (ha0 : a ≠ 0) (haM : a < M) (m : ℤ) :
    1 / (M : ℝ) ≤ |(m : ℝ) + (a : ℝ) / M| := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) haM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have aux_sym_8036 : (M : ℤ) * m + (a : ℤ) ≠ 0 := by
    intro h
    have hlt : (a : ℤ) < M := by exact_mod_cast haM
    have hpos : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · nlinarith
  have h1 : (1 : ℝ) ≤ |(((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs aux_sym_8036
  have h2 : (m : ℝ) + (a : ℝ) / M = (((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  rw [h2, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem norm_exp_le_lem_23 (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ τ, AuxNs1503 c τ → ∀ (j : Fin (g' + 1))
      (a : aux_sym_10374 (g' + 1) M),
        ‖matrixComplexDef_138 M τ a - matrixComplexDef_51 M j τ a‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  classical
  refine ⟨Real.pi * c / 2, by positivity, fun M hM => ?_⟩
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S : aux_sym_10374 (g' + 1) M → ℝ := fun a => ∑' n : Fin (g' + 1) → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2) with h_step_38171
  refine ⟨∑ a, S a, fun τ hτ j a => ?_⟩
  set E := Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) with hE
  have hG := exp_sum_lem_5 hδ fun k => ((a.1 k : ℕ) : ℝ) / M
  have hS : S a ≤ ∑ a, S a :=
    Finset.single_le_sum (f := S) (fun a _ => tsum_nonneg fun n => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hfin : ∀ F : (Fin (g' + 1) → ℤ) → ℂ, (∀ n, ‖F n‖ ≤ E *
      Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2)) →
      ‖∑' n, F n‖ ≤ (∑ a, S a) * E := fun F hF =>
    (norm_sum_le_of_complex_lem_2 hG E hF).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
  have hf := aux_lem_21798 hτ.1 a
  rw [sum_eq_of_matrix_complex_lem]
  by_cases ha : (a.1 j : ℕ) = 0
  ·
    set f : (Fin (g' + 1) → ℤ) → ℂ := fun n => aux_sym_8395 τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) with h_step_21895
    have aux_sym_8921 : matrixComplexDef_51 M j τ a = ∑' n, if n j = 0 then f n else 0 := by
      simp only [matrixComplexDef_51, ha, ↓reduceIte]
      rw [sum_eq_of_matrix_complex_lem]
      have hinj : Function.Injective fun m : Fin g' → ℤ => (Fin.insertNth j 0 m : Fin (g' + 1) → ℤ) := by
        intro m m' h
        funext i
        simpa using congrFun h (j.succAbove i)
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun m => ?_
        simp only [Fin.insertNth_apply_same, ↓reduceIte, h_step_21895]
        rw [eq_of_matrix_complex_lem_87 j τ _ (by simp [ha])]
        congr 1
        funext i
        simp [aux_sym_10374.erase]
      · intro n hn
        have h0 : n j = 0 := by
          by_contra h
          exact hn (by simp [h])
        refine ⟨Fin.removeNth j n, ?_⟩
        simp only [Fin.insertNth_removeNth, ← h0, Function.update_eq_self]
    have hs1 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then f n else 0 :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [h_step_21895])
    have aux_sym_4074 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then 0 else f n :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [h_step_21895])
    have hsplit : ∑' n, f n = (∑' n, if n j = 0 then f n else 0) + ∑' n, if n j = 0 then 0 else f n := by
      rw [← hs1.tsum_add aux_sym_4074]
      exact tsum_congr fun n => by split_ifs <;> simp
    rw [aux_sym_8921, hsplit, add_sub_cancel_left]
    refine hfin _ fun n => ?_
    split_ifs with hn
    · simp only [norm_zero]
      positivity
    · refine complex_norm_le_of_matrix_lem_2 hc hτ _ _ j ?_
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
      simpa [ha] using h2.trans h1
  ·
    simp only [matrixComplexDef_51, ha, ↓reduceIte, sub_zero]
    exact hfin _ fun n => complex_norm_le_of_matrix_lem_2 hc hτ _ _ j
      (aux_le_lem_6604 ha (a.1 j).isLt (n j))

theorem matrix_complex_le_lem_10 {g M : ℕ} {c : ℝ} (hM : 2 ≤ M) (hA : AuxNs3072 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∃ a : aux_sym_10374 g M, 1 / 2 ≤ ‖matrixComplexDef_138 M τ a‖ := by
  intro τ hτ
  have hδ : 1 / (auxDef_8532 g : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ auxDef_8532 g := by exact_mod_cast aux_le_lem_9677 g
    rw [div_le_one (by linarith)]
    linarith
  have h_step_35176 : AuxNs1631 g c 1 M := (hA g le_rfl).1.mono hδ
  have aux_sym_7333 : 0 < M := by omega
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨l, hl, hL⟩ := matrix_complex_le_lem_13 aux_sym_7333 (0 : Fin g → ℤ)
  have hd := h_step_35176 τ hτ 0 (by simp) 0 (by simp)
  have hθ : (auxDef_3497 0 fun j => ((0 : Fin g → ℤ) j : ℝ) / M) *
      aux_sym_8395 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [auxDef_3497, aux_sym_8395]
  have h_step_23956 : aux_sym_8395 τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [aux_sym_8395]
  rw [hθ, h_step_23956, norm_one, mul_one, hL 0 τ hτ.1 0] at hd
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hsum : ‖∑ a, l a * matrixComplexMultisetDef_6 0 M τ 0 a‖ ≤ 1 / 2 := by
    calc ‖∑ a, l a * matrixComplexMultisetDef_6 0 M τ 0 a‖ ≤ ∑ a, ‖l a‖ * ‖matrixComplexMultisetDef_6 0 M τ 0 a‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ a, ‖l a‖ * (1 / 2) := Finset.sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← eq_of_matrix_complex_lem_196]
          exact (hneg a).le
      _ = (∑ a, ‖l a‖) * (1 / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := one_mul _
  have h_step_41736 : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_step_35581 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * matrixComplexMultisetDef_6 0 M τ 0 a)
  rw [norm_sub_rev, norm_one] at h_step_35581
  linarith

theorem norm_le_lem_158 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
      ∃ a : aux_sym_10374 g M, 1 / 2 ≤ ‖matrixComplexDef_138 M τ a‖ := by
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨max M₀ 2, fun M hM =>
    matrix_complex_le_lem_10 ((le_max_right M₀ 2).trans hM) (h_step_7816 M ((le_max_left M₀ 2).trans hM))⟩

end aux_sym_5167.aux_sym_6953
