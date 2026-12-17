import Proofs.Matrix.MatrixComplexFinsetEq11
import Proofs.Matrix.MatrixDetLinearMapDefs2
import Proofs.Convex.ConvexMatrixDet3

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixComplexDef_161 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem aux_eq_lem_135 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem aux_eq_lem_12950 (i : ν) (a b : auxDef_5114 ν) :
    auxDef_850 (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = auxDef_850 a b := by
  simp only [auxDef_850, aux_eq_lem_135, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def auxDef_10171 (i : ν) : AuxNs393 ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  aux_sym_8482 := 0
  fld_401 l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, aux_sym_1429]⟩
  fld_43 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, aux_sym_1429]⟩
  sym_map := aux_eq_lem_12950 i

omit [Fintype ν] [DecidableEq ν] in
theorem aux_lt_lem_291 (h : AuxNs628 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem aux_ne_zero_lem_1000 (h : AuxNs628 W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using aux_lt_lem_291 h i

theorem det_eq_of_matrix_complex_lem_18 (i : ν) (W : Matrix ν ν ℂ) : (matrixComplexDef_161 i W).det = 1 / W i i := by
  rw [matrixComplexDef_161, ← cramer_apply, cramer_one]
  simp

theorem eq_of_matrix_complex_lem_48 (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (matrixComplexDef_161 i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (matrixComplexDef_161 i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, aux_eq_lem_135, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem of_matrix_complex_lem_19 (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    matrixComplexDef_99 i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [aux_eq_lem_135 x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (matrixComplexDef_99 j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [matrixComplexDef_99, hk]; ring
    rw [Pi.add_apply, this]
    simp [matrixComplexDef_99]; ring
  · have : (matrixComplexDef_99 i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [matrixComplexDef_99, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [matrixComplexDef_99, hj]; ring

theorem aux_eq_lem_10491 (h : AuxNs628 W) (i : ν) (a : auxDef_5114 ν) :
    matrixComplexDef_131 (matrixComplexDef_99 i W) ((auxDef_10171 i).map a) = matrixComplexDef_161 i W *ᵥ matrixComplexDef_131 W
      a := by
  have hτ := aux_ne_zero_lem_1000 h i
  have hx : Function.update (complexDef_592 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : complexDef_592 ((auxDef_10171 i).map a).1 = Function.update
    (Function.update (complexDef_592 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexDef_592, auxDef_10171]
  have e2 : complexDef_592 ((auxDef_10171 i).map a).2 = Function.update (complexDef_592 a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexDef_592, auxDef_10171]
  have aux_sym_7858 (j : ν) :
    (W *ᵥ Function.update (complexDef_592 a.1) i 0) j = (W *ᵥ complexDef_592 a.1) j - W j i * a.1
    i := by
    rw [aux_eq_lem_135, mulVec_add]
    simp [complexDef_592]; ring
  funext j
  rw [eq_of_matrix_complex_lem_48, matrixComplexDef_131, e1, e2, of_matrix_complex_lem_19 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [matrixComplexDef_131, Pi.add_apply, Function.update_self, aux_sym_7858, ite_true, complexDef_592]
    field_simp; ring
  · simp only [matrixComplexDef_131, Pi.add_apply, Function.update_of_ne hj, aux_sym_7858, hj, ite_false,
      complexDef_592]
    field_simp; ring

omit [Fintype ν] in
private theorem aux_lem_19444 (h : W.IsSymm) (i : ν) : (matrixComplexDef_99 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [matrixComplexDef_99, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem of_complex_lem_445 (h : AuxNs628 W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixComplexDef_99 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [of_matrix_complex_lem_19 W hx, aux_eq_lem_135 x, add_dotProduct, single_dotProduct,
    Function.update_self,
    aux_eq_lem_135, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem aux_lem_24135 (h : AuxNs628 W) (i : ν) :
    AuxNs628 (matrixComplexDef_99 i W) := by
  have hs := aux_lem_19444 h.1 i
  have hτ := aux_ne_zero_lem_1000 h i
  have hp := aux_lt_lem_291 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (complexDef_592 y ⬝ᵥ Ω *ᵥ complexDef_592 y).im := by
    rw [eq_of_complex_lem_493, aux_eq_lem_7457, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : complexDef_592 x' i = 0 := by simp [complexDef_592, hx']
  have e1 : complexDef_592 x = Function.update (complexDef_592 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexDef_592, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ complexDef_592 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ complexDef_592 x') i) / W i i, by field_simp; ring⟩
  have e2 : complexDef_592 (x' + Pi.single i s.re) = complexDef_592 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexDef_592]
  have aux_sym_7858 : complexDef_592 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ complexDef_592 x') i := by
    rw [eq_of_complex_lem_152 h.1, single_dotProduct]
  have aux_sym_755 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixComplexDef_99 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, of_complex_lem_445 h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, aux_sym_7858,
      single_dotProduct, Pi.add_apply, aux_sym_755, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have aux_sym_8919 : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [aux_sym_8919] using hy
    have aux_sym_6739 : s.im ≠ 0 := fun aux_sym_6739 => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext aux_sym_8919 aux_sym_6739
      by_cases hj : j = i
      · have : complexDef_592 (0          : ν → ℝ) = 0 := by funext k; simp [complexDef_592]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem aux_eq_lem_9866 {i : ν} (hτ : W i i ≠ 0) :
    matrixComplexDef_99 i (matrixComplexDef_99 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixComplexDef_99, hj, hk] <;> field_simp
  ring

theorem aux_eq_lem_11573 (h : AuxNs628 W) (i : ν) :
    ∃ Z, AuxNs628 Z ∧ matrixComplexDef_99 i Z = W := by
  have h2 := aux_lem_24135 (aux_lem_24135 h i) i
  refine ⟨_, aux_lem_24135 h2 i, ?_⟩
  rw [aux_eq_lem_9866 (aux_ne_zero_lem_1000 h2 i), aux_eq_lem_9866 (aux_ne_zero_lem_1000 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def auxDef_8145 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem of_complex_lem_861 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    eq_of_complex_lem_152 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem eq_of_complex_lem_1099 (h : AuxNs628 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixComplexDef_161 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := aux_ne_zero_lem_1000 h i
  have e : matrixComplexDef_161 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [eq_of_matrix_complex_lem_48]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, eq_of_complex_lem_152 h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem complex_sum_eq_zero_lem_5 (h : AuxNs628 W) (i : ν) (z : ν → ℂ) : matrixComplexSumDef_18 W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    complexExpDef_7 ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem_5 h.2
  have hs : Summable fun l : ν → ℤ =>
    complexExpDef_7 ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (exp_sum_lem_4.mul_left _) fun l =>
      norm_le_lem_200 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [matrixComplexSumDef_18, ← (auxDef_8145 i).tsum_eq]
  refine ((auxDef_8145 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((auxDef_8145 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [auxDef_8145, m.2]
    · simp [auxDef_8145, hj]
  simp only [Function.comp_apply, e]
  rw [of_complex_lem_861 h.1, eq_of_complex_lem_1045, jacobiTheta₂_term]
  simp only [complexExpDef_7]
  congr 2
  ring

private theorem complex_lem_388 (h : AuxNs628 W) (i : ν) (z : ν → ℂ) :
    matrixComplexSumDef_18 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * complexExpDef_7 (-(z i ^ 2 / W i i)) * matrixComplexSumDef_18
      (matrixComplexDef_99 i W) (matrixComplexDef_161 i W *ᵥ z) := by
  have h0 := aux_ne_zero_lem_1000 h i
  rw [complex_sum_eq_zero_lem_5 h i, complex_sum_eq_zero_lem_5 (aux_lem_24135 h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixComplexDef_99 i W *ᵥ x = matrixComplexDef_161 i W *ᵥ W *ᵥ x := by
    have e := of_matrix_complex_lem_19 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, eq_of_matrix_complex_lem_48]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixComplexDef_99 i W i i = -1 / W i i := by simp [matrixComplexDef_99]
  have aux_sym_7858 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = complexExpDef_7
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [complexExpDef_7]
    congr 1
    ring
  have aux_sym_755 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixComplexDef_161 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [eq_of_complex_lem_1099 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, aux_sym_7858, ← mulVec_smul, ← mulVec_add, eq_of_matrix_complex_lem_48,
    eq_of_matrix_complex_lem_48,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have aux_sym_6595 := congrArg complexExpDef_7 aux_sym_755
  rw [eq_of_complex_lem_1045, eq_of_complex_lem_1045] at aux_sym_6595
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * aux_sym_6595

theorem complex_lem_171 (h : AuxNs628 W) (i : ν) :
    (auxDef_10171 i).AuxNs4634 W (matrixComplexDef_99 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := aux_ne_zero_lem_1000 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixComplexDef_161 i W, ?_, aux_eq_lem_10491 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_eq_of_matrix_complex_lem_18, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : aux_decl_185 2 (auxDef_10171 i).aux_sym_8482 = 0 := by
      rw [show (auxDef_10171 i).aux_sym_8482 = 0 from rfl]
      ext j <;> simp [aux_decl_185, aux_sym_1429]
    have e1 : complexDef_592 ((auxDef_10171 i).map a).1 = complexDef_592 a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((auxDef_10171 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [complexDef_592]
      · simp [complexDef_592, hj]
    have e2 : complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 W a + -(matrixComplexDef_131 W a i ^ 2 / W i i) =
        complexDef_592 ((auxDef_10171 i).map a).1 ⬝ᵥ matrixComplexDef_161 i W *ᵥ matrixComplexDef_131 W a := by
      have aux_sym_7858 : matrixComplexDef_131 W a i = (W *ᵥ complexDef_592 a.1) i + a.2 i := rfl
      rw [eq_of_complex_lem_1099 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, aux_sym_7858, complexDef_592,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, aux_decl_655, add_zero, matrixComplexDef_110, matrixComplexDef_110, aux_eq_lem_10491 h,
      complex_lem_388 h i, ← e2, eq_of_complex_lem_1045]
    simp only [auxDef_850, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, aux_eq_lem_15405]
    ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.aux_sym_169 (n : ℕ) (a : auxDef_5114 ν) : AuxNs56 n a a :=
  ⟨0, by rw [aux_decl_185, aux_eq_zero_lem_1519, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.trans {n : ℕ} {a b c : auxDef_5114 ν} (h : AuxNs56 n a b)
    (h' : AuxNs56 n b c) :
    AuxNs56 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', aux_decl_185, aux_decl_185, aux_decl_185, aux_eq_lem_5877,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs56.aux_lem_32055 {n : ℕ} {a b : auxDef_5114 ν} (hn : Even n) (h0 : n ≠ 0)
    (h : AuxNs56 2 a b) :
    AuxNs56 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have aux_sym_5270 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, aux_decl_185, aux_decl_185, aux_eq_lem_14980, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem AuxNs4456.aux_eq_lem_15292 (γ : AuxNs4456 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (aux_decl_185 M l) = aux_decl_185 M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.fld_2461 M (aux_decl_185 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.aux_lem_32055 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem AuxNs4456.aux_lem_9833 : ∃ γ : AuxNs4456 ν, ∀ Ω, γ.aux_sym_9908 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, AuxNs56.aux_sym_169 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem AuxNs4456.aux_exists_lem_533 (γ δ : AuxNs4456 ν) :
    ∃ ε : AuxNs4456 ν, ∀ Ω W Z, γ.aux_sym_9908 Ω W → δ.aux_sym_9908 W Z → ε.aux_sym_9908 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.fld_2461 n _ _).trans (γ.fld_2461 n a a'),
    ((δ.fld_2461 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.aux_sym_9126, δ.aux_sym_9126, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.aux_eq_lem_15292 hM h0 l
      rw [mul_pow, hl, γ.aux_sym_757 M l hM, δ.aux_sym_757 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end AuxNs4304

end
