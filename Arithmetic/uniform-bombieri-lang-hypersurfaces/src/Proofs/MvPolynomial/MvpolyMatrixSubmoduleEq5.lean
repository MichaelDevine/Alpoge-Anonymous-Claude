import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyComplexEval6
import Proofs.Measure.MeasureMvpolyMatrixEq8

noncomputable section

open Metric

namespace aux_sym_5167.AuxNs5459.MvpolyMatrixNs45

open MeasureMvpolyNs26 MvpolyComplexNs5

variable {N n R : ℕ}

private theorem aux_eq_lem_3686 (v : AuxStruct22 n) : aux_sym_1914 v = (star v ⬝ᵥ v).re := by
  simp only [aux_sym_1914, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem complex_eq_lem_169 (v : AuxStruct22 N) : star v ⬝ᵥ v = (aux_sym_1914 v : ℂ) := by
  simp only [aux_sym_1914, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem matrix_eq_of_complex_lem_7 (M : Matrix (Fin n) (Fin n) ℂ) (w : AuxStruct22 n) :
    aux_sym_1914 (M.mulVec w) = aux_sym_1413 (M.conjTranspose * M) w := by
  rw [aux_eq_lem_3686, aux_sym_1413, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem matrix_eq_of_complex_lem_5 (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : AuxStruct22 n) : aux_sym_1413 (s.conjTranspose * c * s) w = aux_sym_1413 c (s.mulVec w) := by
  simp only [aux_sym_1413]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem complex_eq_lem_492 (y V : AuxStruct22 N) (l : Fin N) :
    complexDef_585 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (aux_sym_1914 y : ℂ)) := by
  simp only [complexDef_585, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem aux_eq_zero_lem_1665 {y : AuxStruct22 N} (hy : y ≠ 0) (l : Fin N) : complexDef_585 y l ⬝ᵥ y = 0 := by
  have hm : (aux_sym_1914 y : ℂ) ≠ 0 := by exact_mod_cast (aux_lt_lem_788 hy).ne'
  rw [complex_eq_lem_492, complex_eq_lem_169, div_self hm, mul_one, sub_self]

private theorem norm_sum_eq_lem_6 {y : AuxStruct22 N} (hy : y ≠ 0) (V : AuxStruct22 N) :
    aux_decl_566 y V = (∑ l, ‖complexDef_585 y l ⬝ᵥ V‖ ^ 2) / aux_sym_1914 y := by
  have hm := aux_lt_lem_788 hy
  have aux_sym_2239 : (aux_sym_1914 y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖complexDef_585 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (aux_sym_1914 V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (aux_sym_1914 y : ℂ) := by
    rw [← complex_eq_lem_169 V]
    push_cast
    simp_rw [complex_eq_lem_492, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (aux_sym_1914 y : ℂ) := complex_eq_lem_169 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (aux_sym_1914 y : ℂ))) *
        (V l - y l * (p / (aux_sym_1914 y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (aux_sym_1914 y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (aux_sym_1914 y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (aux_sym_1914 y : ℂ)) * (p / (aux_sym_1914 y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have aux_sym_4750 : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [aux_sym_4750]
    field_simp
    ring
  have aux_sym_4918 : (∑ l, ‖complexDef_585 y l ⬝ᵥ V‖ ^ 2 : ℝ) = aux_sym_1914 V - ‖star y ⬝ᵥ V‖ ^ 2 / aux_sym_1914 y := by
    exact_mod_cast key
  rw [aux_sym_4918, aux_decl_566]
  field_simp

private theorem sum_eq_lem_504 (h_step_41740 : complexDef_582) {C : Cone N n} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N}
    {L : ℂ → Fin (n + 1) → AuxStruct22 N} (hX : C.AuxNs5952 X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : AuxStruct22 N} (hV : C.AuxNs410 (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → AuxStruct22 N) a := by
  obtain ⟨hF, h_step_35907⟩ := hX z hz
  have h_step_26873 := ((h_step_41740 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_26873
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, h_step_35907, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem mvpoly_matrix_of_complex_lem_3 (h_step_41740 : complexDef_582) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N} (hX : C.AuxNs5952 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : AuxStruct22 N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (aux_sym_313 σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, aux_sym_313 σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [sum_eq_lem_504 h_step_41740 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, aux_sym_313, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem matrix_eq_of_complex_lem_3 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → AuxStruct22 N) (z : ℂ) (ξ : AuxStruct22 N) :
    (fun j => ξ ⬝ᵥ aux_sym_5633 U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [aux_sym_5633, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem matrix_sum_of_complex_lem {X : ℂ → AuxStruct22 N} {z : ℂ} (h_step_54353 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → AuxStruct22 N) :
    ∑ j, aux_decl_566 (X z) (aux_sym_5633 U B z j) =
      (∑ l, aux_sym_1914 ((Matrix.of (U z)).mulVec fun a => complexDef_585 (X z) l ⬝ᵥ B z a)) / aux_sym_1914 (X z) := by
  simp_rw [norm_sum_eq_lem_6 h_step_54353, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrix_eq_of_complex_lem_3]
  rfl

private theorem mvpoly_matrix_of_complex_lem_2 (h_step_41740 : complexDef_582) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N} (hX : C.AuxNs5952 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z)) (fun a => complexDef_585 (X z) l ⬝ᵥ B z a) =
      aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X z)) fun i => complexDef_585 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [mvpoly_matrix_of_complex_lem_3 h_step_41740 hσ hX hz (aux_eq_zero_lem_1665 (hX z hz).1.1.1 l)]
  exact matrix_eq_of_complex_lem_5 _ _ _

theorem sum_le_of_mvpoly_matrix_lem {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l))
    (h_step_41740 : complexDef_582) {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N}
    (hX : C.AuxNs5952 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, aux_sym_1914 (X z) ^ β * aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z)) w ≤
      aux_sym_1914 ((Matrix.of (U z)).mulVec w)) :
    aux_sym_1914 (X z) ^ β * aux_sym_257 σ c (X z) ≤ ∑ j, aux_decl_566 (X z) (aux_sym_5633 U B z j) := by
  have h_step_54353 := (hX z hz).1.1.1
  rw [matrix_sum_of_complex_lem h_step_54353, aux_sym_257, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (aux_lt_lem_788 h_step_54353).le
  rw [← mvpoly_matrix_of_complex_lem_2 h_step_41740 c hσ hX hz l]
  exact hle _

theorem sum_eq_of_mvpoly_matrix_lem {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l))
    (h_step_41740 : complexDef_582) {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N}
    (hX : C.AuxNs5952 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_step_54005 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 σ c L X z)) :
    ∑ j, aux_decl_566 (X z) (aux_sym_5633 U B z j) = aux_sym_257 σ c (X z) := by
  rw [matrix_sum_of_complex_lem (hX z hz).1.1.1, aux_sym_257]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrix_eq_of_complex_lem_7, h_step_54005, mvpoly_matrix_of_complex_lem_2 h_step_41740 c hσ hX hz l]

private theorem continuous_of_mvpoly_complex_lem_5 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : AuxStruct22 N} (hy : y ≠ 0) :
    ContinuousAt (aux_sym_257 σ c) y := by
  have hm : aux_sym_1914 y ≠ 0 := (aux_lt_lem_788 hy).ne'
  have h_step_36865 : Continuous fun y : AuxStruct22 N => aux_sym_1914 y := by unfold aux_sym_1914; fun_prop
  have h_step_35614 : ∀ i j, ContinuousAt (fun y : AuxStruct22 N => mvpolyMatrixComplexDef_7 c y i j) y := by
    intro i j
    have h := ((MeasureMvpolyNs25.of_mvpoly_complex_lem_18 c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have aux_sym_398 : ∀ i k, Continuous fun y : AuxStruct22 N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have aux_sym_10077 : ∀ l k, ContinuousAt (fun y : AuxStruct22 N => complexDef_585 y l k) y := by
    intro l k
    unfold complexDef_585
    have : ContinuousAt (fun y : AuxStruct22 N => ((aux_sym_1914 y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp h_step_36865).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold aux_sym_257 aux_sym_1413
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ h_step_36865.continuousAt hm
  fun_prop (disch := assumption)

theorem le_of_mvpoly_lem_24 (h_step_41740 : complexDef_582) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.aux_sym_8060, aux_sym_1914 y = 1 → aux_sym_257 σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((h_step_41740 N n C).1.bddAbove_image (f := aux_sym_257 σ c)
    fun y hy => (continuous_of_mvpoly_complex_lem_5 σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end aux_sym_5167.AuxNs5459.MvpolyMatrixNs45
