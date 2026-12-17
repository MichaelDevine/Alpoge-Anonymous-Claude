module
public import Proofs.Matrix.MatrixComplex12
public import Proofs.Matrix.MatrixDetComplex40
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem det_prod_eq_of_matrix_lem_3 {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem eq_of_complex_lem_188 (x : optionDef_95 g → ℂ) (t : ℂ) (p : auxDef_8359 g) :
    matrixDef_67 (x + t • Pi.single (some p) 1) = matrixDef_67 x + t • matrixComplexDef_129 p := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem eq_of_complex_lem_1093 (x : optionDef_95 g → ℂ) (t : ℂ) :
    matrixDef_67 (x + t • Pi.single none 1) = matrixDef_67 x := by
  simp [matrixDef_67]

private theorem aux_eq_lem_10523 (p : auxDef_8359 g) (a c : Fin g) :
    matrixComplexDef_129 p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [matrixComplexDef_129, Matrix.single_apply]

private theorem eq_of_matrix_complex_lem_206 (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : auxDef_8359 g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • matrixComplexDef_129 p) a c = τ a c := by
  simp [aux_eq_lem_10523, h, h']

private theorem eq_zero_of_matrix_complex_lem_21 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : auxDef_8359 (g + 1)) :
    matrixComplexDef_112 (matrixComplexDef_99 τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [matrixComplexDef_112, matrixComplexDef_99, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem eq_of_matrix_complex_lem_266 {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : auxDef_8359 (g + 1)) (h_step_44196 : σ 0 0 = τ 0 0) (h_step_42554 : σ p.1.1 0 = τ p.1.1 0)
    (aux_sym_3145 : σ 0 p.1.2 = τ 0 p.1.2) (h_step_11541 : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    matrixComplexDef_112 (matrixComplexDef_99 σ) p = matrixComplexDef_112 (matrixComplexDef_99 τ) p := by
  rw [eq_zero_of_matrix_complex_lem_21, eq_zero_of_matrix_complex_lem_21, h_step_44196, h_step_42554, aux_sym_3145, h_step_11541]

private theorem ne_zero_of_complex_lem_93 {y : optionDef_95 (g + 1) → ℂ} (hy : AuxNs1421 (matrixDef_67 y)) :
    matrixDef_67 y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem mem_of_complex_lem_193 {y : optionDef_95 (g + 1) → ℂ} (hy : AuxNs1421 (matrixDef_67 y)) :
    -I * matrixDef_67 y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem complex_lem_257 (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : optionDef_95 g → ℂ => matrixDef_67 y i j) := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem complex_lem_205 :
    ContDiffOn ℂ ∞ (matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68) (aux_sym_1936 (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : optionDef_95 (g + 1) → ℂ => matrixDef_67 y i j)
      (aux_sym_1936 (g + 1)) := fun i j => (complex_lem_257 i j).contDiffOn
  have h0 : ∀ y ∈ (aux_sym_1936 (g + 1) : Set (optionDef_95 (g + 1) → ℂ)), matrixDef_67 y 0 0 ≠ 0 :=
    fun y hy => ne_zero_of_complex_lem_93 hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => mem_of_complex_lem_193 hy
    exact (contDiff_apply ℂ ℂ (none : optionDef_95 (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [matrixComplexDef_155, Option.elim_some, eq_zero_of_matrix_complex_lem_21]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def auxDef_332 : optionDef_95 (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def auxDef_11030 (p : auxDef_8359 (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem sum_eq_lem_658 : ∑ p : auxDef_8359 (g + 1), auxDef_11030 p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : auxDef_8359 (g + 1), auxDef_11030 p = ∑ p : auxDef_8359 (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem complex_deriv_eq_lem_40 {F : (optionDef_95 (g + 1) → ℂ) → optionDef_95 (g + 1) → ℂ}
    {x : optionDef_95 (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : optionDef_95 (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : optionDef_95 (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : optionDef_95 (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem det_linear_map_lem_2 (x : aux_sym_1936 (g + 1)) :
    LinearMap.det (fderiv ℂ (matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68) x.1 :
        (optionDef_95 (g + 1) → ℂ) →ₗ[ℂ] optionDef_95 (g + 1) → ℂ) =
      (-I) ^ (g + 2) * matrixComplexDef_68 (matrixDef_67 x.1) ^ (2 * (g + 1) + 3) := by
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  have hF : DifferentiableAt ℂ (matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68) x.1 :=
    (complex_lem_205.contDiffAt ((aux_sym_1936 (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : matrixDef_67 x.1 0 0 ≠ 0 := ne_zero_of_complex_lem_93 hx
  have hnone : ∀ t : ℂ, matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68 (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * matrixComplexDef_68 (matrixDef_67 x.1) := by
    intro t
    simp [matrixComplexDef_155, eq_of_complex_lem_1093]
  have hsome : ∀ (t : ℂ) (p q : auxDef_8359 (g + 1)),
      matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68 (x.1 + t • Pi.single (some q) 1) (some p) =
        matrixComplexDef_112 (matrixComplexDef_99 (matrixDef_67 x.1 + t • matrixComplexDef_129 q)) p := by
    intro t p q
    simp [matrixComplexDef_155, eq_of_complex_lem_188]
  rw [← LinearMap.det_toMatrix']
  rw [det_prod_eq_of_matrix_lem_3 _ auxDef_332 ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, complex_deriv_eq_lem_40 hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68
        (x.1 + t • Pi.single none 1) none) 0 = matrixComplexDef_68 (matrixDef_67 x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (matrixComplexDef_68 (matrixDef_67 x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : auxDef_8359 (g + 1), deriv (fun t : ℂ => matrixComplexDef_155 (g := g + 1) matrixComplexDef_99
        matrixComplexDef_68 (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (matrixDef_67 x.1 0 0)⁻¹ ^ auxDef_11030 p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [auxDef_11030]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => matrixDef_67 x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrixDef_67 x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(matrixDef_67 x.1 0 0 + 2 * t)⁻¹ / 2)
              ((matrixDef_67 x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [eq_zero_of_matrix_complex_lem_21, aux_eq_lem_10523]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (matrixDef_67 x.1 0 j + t) / matrixDef_67 x.1 0 0)
              ((matrixDef_67 x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (matrixDef_67 x.1 0 j)).div_const (matrixDef_67 x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [eq_zero_of_matrix_complex_lem_21, aux_eq_lem_10523, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (matrixDef_67 x.1 i i + 2 * t - matrixDef_67 x.1 i 0 * matrixDef_67 x.1 0 i / matrixDef_67 x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrixDef_67 x.1 i i)).sub_const
              (matrixDef_67 x.1 i 0 * matrixDef_67 x.1 0 i / matrixDef_67 x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [eq_zero_of_matrix_complex_lem_21, aux_eq_lem_10523, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              matrixDef_67 x.1 i j + t - matrixDef_67 x.1 i 0 * matrixDef_67 x.1 0 j / matrixDef_67 x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (matrixDef_67 x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [eq_zero_of_matrix_complex_lem_21, aux_eq_lem_10523, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, sum_eq_lem_658]
    have hf2 : matrixComplexDef_68 (matrixDef_67 x.1) ^ 2 = (-I * matrixDef_67 x.1 0 0)⁻¹ := by
      rw [matrixComplexDef_68, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show matrixComplexDef_68 (matrixDef_67 x.1) ^ (2 * (g + 1) + 3) =
      matrixComplexDef_68 (matrixDef_67 x.1) * (matrixComplexDef_68 (matrixDef_67 x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(matrixComplexDef_68 (matrixDef_67 x.1) * (matrixDef_67 x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q h_step_1349 hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, complex_deriv_eq_lem_40 hF]
    suffices h : (fun t : ℂ => matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68
        (x.1 + t • Pi.single q 1) o) = fun _ => matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68 x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl h_step_1349
      | some p => simp [matrixComplexDef_155, eq_of_complex_lem_1093]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have h_step_51276 : a ≤ c := hac
      cases o with
      | none =>
        simp only [auxDef_332] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have h_step_44196 : (matrixDef_67 x.1 + t • matrixComplexDef_129 ⟨(a, c), hac⟩) 0 0 = matrixDef_67 x.1 0 0 :=
          eq_of_matrix_complex_lem_206 _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [matrixComplexDef_155, eq_of_complex_lem_188, matrixComplexDef_68, h_step_44196]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have aux_sym_8036 : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact h_step_1349 rfl
        simp only [auxDef_332] at hb
        rw [hsome, show matrixComplexDef_155 (g := g + 1) matrixComplexDef_99 matrixComplexDef_68 x.1 (some ⟨(i, j), hij⟩) =
          matrixComplexDef_112 (matrixComplexDef_99 (matrixDef_67 x.1)) ⟨(i, j), hij⟩ from rfl]
        apply eq_of_matrix_complex_lem_266 <;>
          apply eq_of_matrix_complex_lem_206 <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb aux_sym_8036 h_step_51276 hij' ⊢ <;>
          split_ifs at hb <;> omega

end aux_sym_5167.aux_sym_6953
