import Proofs.MvPolynomial.MvpolyMatrixComplex43
import Proofs.MvPolynomial.MvpolyComplexEval6

noncomputable section

open Metric

namespace aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs58

open aux_sym_5167.AuxNs5459.MvpolyComplexNs5 aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs41

variable {N n R P : ℕ}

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

theorem matrix_eq_of_complex_lem_7 (M : Matrix (Fin n) (Fin n) ℂ) (w : AuxStruct22 n) :
    aux_sym_1914 (M.mulVec w) = aux_sym_1413 (M.conjTranspose * M) w := by
  rw [aux_eq_lem_3686, aux_sym_1413, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

theorem matrix_eq_of_complex_lem_5 (s : Matrix (Fin R) (Fin n) ℂ) (h : Matrix (Fin R) (Fin R) ℂ)
    (w : AuxStruct22 n) : aux_sym_1413 (s.conjTranspose * h * s) w = aux_sym_1413 h (s.mulVec w) := by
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

theorem sum_eq_of_mvpoly_complex_lem_3 {K : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (u : Fin K → ℂ)
    (b : Fin K → AuxStruct22 R) : aux_decl_119 σ y (∑ a, u a • b a) = ∑ a, u a • aux_decl_119 σ y (b a) := by
  funext l
  simp only [aux_decl_119, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem mvpoly_eval_eq_of_complex_lem_4 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (i : Fin R) :
    aux_decl_119 σ y (Pi.single i 1) = fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [aux_decl_119, Pi.single_apply]

theorem lin_indep_lem_67 {k m : ℕ} {v : Fin k → AuxStruct22 m} {L : Fin k → AuxStruct22 m}
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem of_complex_dist_lem_6 {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.AuxNs146 (X z) (c z) :=
  ⟨(hX.1 z hz).1, lin_indep_lem_67 (hX.1 z hz).2⟩

theorem aux_lem_13075 (hPL : auxDef_3803) {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (i : Fin C.R) : ∃ a₀ : ℂ, (fun a => MvPolynomial.eval (X z) (C.value i a)) =
      a₀ • C.aux_sym_77 (X z) (c z) 0 + ∑ k, aux_sym_313 C.value L X z i k • aux_decl_119 C.value (X z) (c z k) ∧
      (fun l => MvPolynomial.eval (X z) (C.field i l)) =
      a₀ • X z + ∑ k, aux_sym_313 C.value L X z i k • aux_decl_119 C.field (X z) (c z k) := by
  have h_step_35907 := (hX.1 z hz).2
  obtain ⟨a₀, a, aux_sym_6589, hf⟩ := ((hPL N n C (X z) (hX.1 z hz).1).2.1 (c z) (of_complex_dist_lem_6 hX hz)).1
    (Pi.single i 1)
  have ha : ∀ k, a k = aux_sym_313 C.value L X z i k := by
    intro k
    have h1 := congrArg (fun v => L z k.succ ⬝ᵥ v) aux_sym_6589
    have h2 : ∀ j, L z k.succ ⬝ᵥ aux_decl_119 C.value (X z) (c z j) = if k = j then 1 else 0 := fun j => by
      simpa [Pair.aux_sym_77, Fin.succ_inj] using h_step_35907 k.succ j.succ
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h2, h_step_35907 k.succ 0, mvpoly_eval_eq_of_complex_lem_4] at h1
    simpa [aux_sym_313, Fin.succ_ne_zero] using h1.symm
  refine ⟨a₀, ?_, ?_⟩
  · rw [← mvpoly_eval_eq_of_complex_lem_4, aux_sym_6589]
    simp only [ha]
  · rw [← mvpoly_eval_eq_of_complex_lem_4, hf]
    simp only [ha]

theorem mvpoly_matrix_of_complex_lem_5 (hPL : auxDef_3803) {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N}
    {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ζ : AuxStruct22 N} (hζ : ζ ⬝ᵥ X z = 0) :
    (fun i => ζ ⬝ᵥ fun l => MvPolynomial.eval (X z) (C.field i l)) =
      (aux_sym_313 C.value L X z).mulVec fun k => ζ ⬝ᵥ aux_decl_119 C.field (X z) (c z k) := by
  funext i
  obtain ⟨a₀, -, hf⟩ := aux_lem_13075 hPL hX hz i
  show _ = ∑ k, aux_sym_313 C.value L X z i k * (ζ ⬝ᵥ aux_decl_119 C.field (X z) (c z k))
  rw [hf, dotProduct_add, dotProduct_smul, hζ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem mvpoly_matrix_of_complex_lem (hPL : auxDef_3803) {C : Pair N n} {T : ℝ} {X : ℂ → AuxStruct22 N}
    {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : AuxStruct22 C.P}
    (hξ : (ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.euler a)) = 0) :
    (fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval (X z) (C.value i a)) =
      (aux_sym_313 C.value L X z).mulVec fun k => ξ ⬝ᵥ aux_decl_119 C.value (X z) (c z k) := by
  funext i
  obtain ⟨a₀, aux_sym_6589, -⟩ := aux_lem_13075 hPL hX hz i
  show _ = ∑ k, aux_sym_313 C.value L X z i k * (ξ ⬝ᵥ aux_decl_119 C.value (X z) (c z k))
  have h0 : C.aux_sym_77 (X z) (c z) 0 = fun a => MvPolynomial.eval (X z) (C.euler a) := rfl
  rw [aux_sym_6589, dotProduct_add, dotProduct_smul, h0, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

theorem matrix_of_complex_lem_8 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → AuxStruct22 C.R) (z : ℂ)
    (y ζ : AuxStruct22 N) : (fun j => ζ ⬝ᵥ aux_decl_119 C.field y (auxDef_4436 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ζ ⬝ᵥ aux_decl_119 C.field y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ζ ⬝ᵥ aux_decl_119 C.field y (c z a))
  simp only [auxDef_4436, sum_eq_of_mvpoly_complex_lem_3, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem matrix_sum_of_complex_lem_3 {C : Pair N n} {X : ℂ → AuxStruct22 N} {z : ℂ} (h_step_54353 : X z ≠ 0)
    (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → AuxStruct22 C.R) :
    ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j)) =
      (∑ l, aux_sym_1914 ((Matrix.of (U z)).mulVec fun a => complexDef_585 (X z) l ⬝ᵥ aux_decl_119 C.field (X z) (c z a))) /
        aux_sym_1914 (X z) := by
  simp_rw [norm_sum_eq_lem_6 h_step_54353, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrix_of_complex_lem_8]
  rfl

private theorem mvpoly_matrix_of_complex_lem_2 (hPL : auxDef_3803) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (l : Fin N) :
    aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 C.value h L X z)) (fun a => complexDef_585 (X z) l ⬝ᵥ aux_decl_119 C.field (X z) (c z a)) =
      aux_sym_1413 (MeasureMvpolyNs26.mvpolyMatrixComplexDef_7 h (X z)) fun i => complexDef_585 (X z) l ⬝ᵥ fun k =>
        MvPolynomial.eval (X z) (C.field i k) := by
  rw [mvpoly_matrix_of_complex_lem_5 hPL hX hz (aux_eq_zero_lem_1665 (hX.1 z hz).1.1 l)]
  exact matrix_eq_of_complex_lem_5 _ _ _

theorem sum_le_of_mvpoly_matrix_lem (hPL : auxDef_3803) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, aux_sym_1914 (X z) ^ β * aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 C.value h L X z)) w ≤
      aux_sym_1914 ((Matrix.of (U z)).mulVec w)) :
    aux_sym_1914 (X z) ^ β * aux_sym_257 C.field h (X z) ≤ ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j)) := by
  have h_step_54353 := (hX.1 z hz).1.1
  rw [matrix_sum_of_complex_lem_3 h_step_54353, aux_sym_257, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (aux_lt_lem_788 h_step_54353).le
  rw [← mvpoly_matrix_of_complex_lem_2 hPL h hX hz l]
  exact hle _

theorem sum_eq_of_mvpoly_matrix_lem (hPL : auxDef_3803) {C : Pair N n} {T : ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ}
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (hX : C.complexDistDef_11 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h_step_54005 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 C.value h L X z)) :
    ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (auxDef_4436 U c z j)) = aux_sym_257 C.field h (X z) := by
  rw [matrix_sum_of_complex_lem_3 (hX.1 z hz).1.1, aux_sym_257]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrix_eq_of_complex_lem_7, h_step_54005, mvpoly_matrix_of_complex_lem_2 hPL h hX hz l]

end aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs58
