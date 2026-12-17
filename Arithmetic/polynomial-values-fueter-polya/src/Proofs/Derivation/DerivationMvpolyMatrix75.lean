module

public import Proofs.MvPolynomial.MvpolyIdealExp

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial AuxNs3019.aux_sym_2892

private def mvpolyDef_88 (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma eq_of_mvpoly_lem_246 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyDef_88 P v (p + q) = mvpolyDef_88 P v p + mvpolyDef_88 P v q := by
  simp [mvpolyDef_88, mul_add, Finset.sum_add_distrib]

private lemma eq_of_mvpoly_lem_114 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyDef_88 P v (p - q) = mvpolyDef_88 P v p - mvpolyDef_88 P v q := by
  simp [mvpolyDef_88, mul_sub, Finset.sum_sub_distrib]

private lemma aux_eq_zero_lem_190 (P v) : mvpolyDef_88 P v 1 = 0 := by
  simp [mvpolyDef_88]

private lemma aeval_eq_of_mvpoly_lem_196 (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    mvpolyDef_88 P v (p ^ 2) = 2 * aeval P p * mvpolyDef_88 P v p := by
  simp only [mvpolyDef_88, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma aux_eq_zero_lem_1260 (P v) (j : Fin 4) : mvpolyDef_88 P v (X (.inl j)) = 0 := by
  simp [mvpolyDef_88]

private lemma aux_eq_lem_6718 (P v) (l₀ : Fin 2 ⊕ Fin 10) : mvpolyDef_88 P v (X (.inr l₀)) = v l₀ := by
  rw [mvpolyDef_88, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma mvpoly_aeval_eq_lem_98 (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = mvpolyDef_88 P (Pi.single l₀ 1) p := by
  rw [mvpolyDef_88, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def auxDef_7340 : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma sum_eq_lem_740 (c : Fin 3) (P v) :
    mvpolyDef_88 P v (mvpolyDef_341 c 0) = 2 * ∑ i, P (.inr (auxDef_4054 c i)) * v (auxDef_4054 c i) := by
  simp [mvpolyDef_341, eq_of_mvpoly_lem_246, eq_of_mvpoly_lem_114, aeval_eq_of_mvpoly_lem_196, aux_eq_zero_lem_1260, aux_eq_lem_6718, Fin.sum_univ_three]
  ring

private lemma aux_eq_lem_15547 (c : Fin 3) (P v) (k : Fin 9) :
    mvpolyDef_88 P v (mvpolyDef_341 c k.succ) = v (.inr k.succ) - v (auxDef_4054 c (auxDef_7340 k)) := by
  fin_cases k <;>
    simp [mvpolyDef_341, auxDef_7340, eq_of_mvpoly_lem_246, eq_of_mvpoly_lem_114, aux_eq_zero_lem_190, aux_eq_zero_lem_1260, aux_eq_lem_6718]

private lemma aux_ne_lem_36 (c i : Fin 3) (k : Fin 9) : auxDef_4054 c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [auxDef_4054, eq_comm, Fin.succ_ne_zero]

private lemma mvpoly_matrix_eq_lem_8 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (mvpolyDef_341 c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, mvpoly_aeval_eq_lem_98, aux_eq_lem_15547,
    Matrix.one_apply]
  simp [Pi.single_apply, aux_ne_lem_36]

private lemma mvpoly_aeval_eq_zero_lem_9 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (mvpolyDef_341 c 0)) = 0 := by
  simp [mvpoly_aeval_eq_lem_98, sum_eq_lem_740, aux_ne_lem_36]

private lemma aux_eq_lem_2960 (c : Fin 3) : auxDef_4054 c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma aux_ne_lem_60 {c i : Fin 3} (h : i ≠ c) : auxDef_4054 c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [auxDef_4054]

private lemma mvpoly_aeval_eq_lem_9 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (mvpolyDef_341 c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [mvpoly_aeval_eq_lem_98, sum_eq_lem_740, Finset.sum_eq_single c]
  · rw [aux_eq_lem_2960, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [aux_ne_lem_60 hi]
  · simp

private lemma aux_eq_lem_10985 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : auxDef_10181 c x x₀ (auxDef_4054 c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def auxDef_2998 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = auxDef_6039 c a then 1 else if j = c then -(x (auxDef_6039 c a) : ℚ) / x c else 0

private def auxDef_11763 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => auxDef_2998 c x a (auxDef_6039 c t))
    (Fin.cons (auxDef_2998 c x a c) fun k => auxDef_2998 c x a (auxDef_7340 k))

private lemma aux_eq_lem_12058 (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    auxDef_11763 c x a (auxDef_4054 c i) = auxDef_2998 c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem aux_lem_17720 : auxDef_12197 := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨auxDef_11763 c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [aux_sym_3072, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [mvpolyDef_341, auxDef_7766, auxDef_10181, auxDef_4054, auxDef_6039] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, mvpoly_matrix_eq_lem_8]
      simp only [Matrix.of_apply, mvpoly_aeval_eq_lem_9, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, mvpoly_aeval_eq_zero_lem_9, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [auxDef_11763, auxDef_2998, auxDef_6039]
  · intro s i
    show mvpolyDef_88 _ (auxDef_11763 c x s) (mvpolyDef_341 c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [sum_eq_lem_740]
      simp only [Sum.elim_inr, aux_eq_lem_10985, aux_eq_lem_12058]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [auxDef_2998, auxDef_6039, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [aux_eq_lem_15547, aux_eq_lem_12058]
      simp [auxDef_11763]

end aux_sym_5167.AuxNs6785.AuxNs6869
