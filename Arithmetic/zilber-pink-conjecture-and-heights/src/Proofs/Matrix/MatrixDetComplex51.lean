import Proofs.Matrix.MatrixDetLinearMapDefs
import Proofs.Matrix.MatrixComplexDerivEq9

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixComplexDef_161 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem aux_eq_lem_135 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem aux_eq_lem_586 (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, aux_eq_lem_135, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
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
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, aux_sym_5846]⟩
  fld_43 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, aux_sym_5846]⟩
  sym_map := aux_eq_lem_586 i

omit [Fintype ν] [DecidableEq ν] in
theorem aux_lt_lem_291 (h : aux_sym_4990 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem aux_ne_zero_lem_1000 (h : aux_sym_4990 W) (i : ν) : W i i ≠ 0 := fun h0 => by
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
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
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

theorem aux_eq_lem_12689 (h : aux_sym_4990 W) (i : ν) (a : V ν) :
    aux_sym_5201 (matrixComplexDef_99 i W) ((auxDef_10171 i).map a) = matrixComplexDef_161 i W *ᵥ aux_sym_5201 W a := by
  have hτ := aux_ne_zero_lem_1000 h i
  have hx : Function.update (aux_sym_822 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : aux_sym_822 ((auxDef_10171 i).map a).1 = Function.update (Function.update (aux_sym_822 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, aux_sym_822, auxDef_10171]
  have e2 : aux_sym_822 ((auxDef_10171 i).map a).2 = Function.update (aux_sym_822 a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, aux_sym_822, auxDef_10171]
  have aux_sym_7858 (j : ν) : (W *ᵥ Function.update (aux_sym_822 a.1) i 0) j = (W *ᵥ aux_sym_822 a.1) j - W j i * a.1 i := by
    rw [aux_eq_lem_135, mulVec_add]
    simp [aux_sym_822]; ring
  funext j
  rw [eq_of_matrix_complex_lem_48, aux_sym_5201, e1, e2, of_matrix_complex_lem_19 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [aux_sym_5201, Pi.add_apply, Function.update_self, aux_sym_7858, ite_true, aux_sym_822]
    field_simp; ring
  · simp only [aux_sym_5201, Pi.add_apply, Function.update_of_ne hj, aux_sym_7858, hj, ite_false, aux_sym_822]
    field_simp; ring

omit [Fintype ν] in
theorem aux_lem_19444 (h : W.IsSymm) (i : ν) : (matrixComplexDef_99 i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixComplexDef_99, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem of_complex_lem_445 (h : aux_sym_4990 W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixComplexDef_99 i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [of_matrix_complex_lem_19 W hx, aux_eq_lem_135 x, add_dotProduct, single_dotProduct, Function.update_self,
    aux_eq_lem_135, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem aux_lem_24135 (h : aux_sym_4990 W) (i : ν) : aux_sym_4990 (matrixComplexDef_99 i W) := by
  have hs := aux_lem_19444 h.1 i
  have hτ := aux_ne_zero_lem_1000 h i
  have hp := aux_lt_lem_291 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (aux_sym_822 y ⬝ᵥ Ω *ᵥ aux_sym_822 y).im := by
    rw [eq_of_complex_lem_647, aux_eq_lem_14910, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : aux_sym_822 x' i = 0 := by simp [aux_sym_822, hx']
  have e1 : aux_sym_822 x = Function.update (aux_sym_822 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, aux_sym_822, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ aux_sym_822 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ aux_sym_822 x') i) / W i i, by field_simp; ring⟩
  have e2 : aux_sym_822 (x' + Pi.single i s.re) = aux_sym_822 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, aux_sym_822]
  have aux_sym_7858 : aux_sym_822 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ aux_sym_822 x') i := by
    rw [eq_of_complex_lem_972 h.1, single_dotProduct]
  have aux_sym_755 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixComplexDef_99 i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, of_complex_lem_445 h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, aux_sym_7858,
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
      · have : aux_sym_822 (0 : ν → ℝ) = 0 := by funext k; simp [aux_sym_822]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem aux_eq_lem_9866 {i : ν} (hτ : W i i ≠ 0) : matrixComplexDef_99 i (matrixComplexDef_99 i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixComplexDef_99, hj, hk] <;> field_simp
  ring

theorem aux_eq_lem_11573 (h : aux_sym_4990 W) (i : ν) : ∃ Z, aux_sym_4990 Z ∧ matrixComplexDef_99 i Z = W := by
  have h2 := aux_lem_24135 (aux_lem_24135 h i) i
  refine ⟨_, aux_lem_24135 h2 i, ?_⟩
  rw [aux_eq_lem_9866 (aux_ne_zero_lem_1000 h2 i), aux_eq_lem_9866 (aux_ne_zero_lem_1000 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end AuxNs4304
