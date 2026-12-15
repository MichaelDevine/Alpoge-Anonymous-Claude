import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582

set_option autoImplicit false

namespace PureShimura.CoreArithmeticNs3740
open Matrix

section h_step_hyp_23312
variable {m : ℕ}

def IsMatrixLinearExistsPred60 (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem matrix_linear_eq_lem_3374 {q : ℕ} {a : ℚ} (h : a.den ∣ q) : IsMatrixLinearExistsPred60 q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem matrix_linear_dvd_lem_30 {q : ℕ} {a : ℚ} (hq : 0 < q) (h : IsMatrixLinearExistsPred60 q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem matrix_linear_eq_lem_9700 {q : ℕ} {a b : ℚ} (ha : IsMatrixLinearExistsPred60 q a) (hb : IsMatrixLinearExistsPred60 q b) : IsMatrixLinearExistsPred60 q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem matrix_linear_eq_lem_13774 {q : ℕ} {a b : ℚ} (ha : IsMatrixLinearExistsPred60 q a) (hb : IsMatrixLinearExistsPred60 q b) : IsMatrixLinearExistsPred60 q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem matrix_linear_eq_lem_8264 {q : ℕ} {a : ℚ} (ha : IsMatrixLinearExistsPred60 q a) : IsMatrixLinearExistsPred60 q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem matrix_linear_eq_lem_3162 {p r : ℕ} {a b : ℚ} (ha : IsMatrixLinearExistsPred60 p a) (hb : IsMatrixLinearExistsPred60 r b) : IsMatrixLinearExistsPred60 (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem matrix_linear_eq_lem_5500 {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : IsMatrixLinearExistsPred60 p a) : IsMatrixLinearExistsPred60 r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem matrix_sum_eq_lem_186 {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, IsMatrixLinearExistsPred60 q (f i)) : IsMatrixLinearExistsPred60 q (∑ i, f i) :=
  Finset.sum_induction f (IsMatrixLinearExistsPred60 q) (fun _ _ => matrix_linear_eq_lem_9700) ⟨0, by simp⟩ (fun i _ => h i)

theorem matrix_linear_prop_of_matrix_lem_210 {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, IsMatrixLinearExistsPred60 p (A i j)) (core_arithmetic_eq_lem_15176 : ∀ i, IsMatrixLinearExistsPred60 r (v i)) (i : Fin m) : IsMatrixLinearExistsPred60 (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact matrix_sum_eq_lem_186 _ fun j => matrix_linear_eq_lem_3162 (hA i j) (core_arithmetic_eq_lem_15176 j)

theorem matrix_linear_prop_of_matrix_lem_244 {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (core_arithmetic_eq_lem_15176 : ∀ i, IsMatrixLinearExistsPred60 r (v i)) (hA : ∀ i j, IsMatrixLinearExistsPred60 p (A i j)) (j : Fin m) : IsMatrixLinearExistsPred60 (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact matrix_sum_eq_lem_186 _ fun i => matrix_linear_eq_lem_3162 (core_arithmetic_eq_lem_15176 i) (hA i j)

def matrixMatrixDef_246 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem matrix_linear_eq_of_matrix_lem_1114 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    matrixMatrixDef_246 ψ u v = - matrixMatrixDef_246 ψ v u := by
  unfold matrixMatrixDef_246
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem matrix_linear_eq_zero_of_matrix_lem_42 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : matrixMatrixDef_246 ψ u u = 0 := by
  have := matrix_linear_eq_of_matrix_lem_1114 hψ u u; linarith

theorem matrix_linear_eq_of_matrix_lem_846 {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    matrixMatrixDef_246 ψ (e *ᵥ u) v = matrixMatrixDef_246 ψ u (e *ᵥ v) := by
  unfold matrixMatrixDef_246
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem matrix_linear_eq_of_matrix_lem_1394 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    matrixMatrixDef_246 ψ u (a • v - b • w) = a * matrixMatrixDef_246 ψ u v - b * matrixMatrixDef_246 ψ u w := by
  simp [matrixMatrixDef_246, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem matrix_sum_eq_zero_lem_12 (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : matrixMatrixDef_246 ψ 0 v = 0 := by
  simp [matrixMatrixDef_246]

theorem matrix_sum_eq_lem_176 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = matrixMatrixDef_246 ψ u v := by
  unfold matrixMatrixDef_246; rw [dotProduct_mulVec]; rfl

def matrixMatrixDef_54 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem matrix_eq_lem_154 (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_eq_lem_1904 (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_eq_of_matrix_lem_556 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    matrixMatrixDef_54 ψ x y *ᵥ v = matrixMatrixDef_246 ψ x v • y - matrixMatrixDef_246 ψ y v • x := by
  unfold matrixMatrixDef_54 matrixMatrixDef_246
  rw [sub_mulVec, matrix_eq_lem_154, matrix_eq_lem_154, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem matrix_linear_eq_of_matrix_lem_540 {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem matrix_linear_lt_of_matrix_lem_4 (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem sum_ne_zero_lem_66 (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have h_step_hyp_42908 : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, h_step_hyp_42908, by simpa [smul_eq_mul] using hc⟩
  have h4 := h_step_hyp_42908 i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem matrix_linear_eq_of_matrix_det_lem_50 (ψ : Matrix (Fin m) (Fin m) ℚ) (witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, IsMatrixLinearExistsPred60 witt_subspace_eq_lem_336 (ψ i j)) (h2 : ∀ i j, IsMatrixLinearExistsPred60 core_arithmetic_exists_lem_182 (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (polynomial_rings_eq_lem_5644 : ℕ) (h_step_hyp_14030 : 0 < polynomial_rings_eq_lem_5644) (matrix_linear_eq_lem_6442 : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, IsMatrixLinearExistsPred60 polynomial_rings_eq_lem_5644 (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, IsMatrixLinearExistsPred60 1 (x i)) ∧ (∀ i, IsMatrixLinearExistsPred60 (polynomial_rings_eq_lem_5644 * core_arithmetic_exists_lem_182) (y i)) ∧ matrixMatrixDef_246 ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - matrixMatrixDef_54 ψ x y) * (e - matrixMatrixDef_54 ψ x y) = e - matrixMatrixDef_54 ψ x y ∧
      (e - matrixMatrixDef_54 ψ x y)ᵀ * ψ = ψ * (e - matrixMatrixDef_54 ψ x y) ∧
      (∀ i j, IsMatrixLinearExistsPred60 (polynomial_rings_eq_lem_5644 * witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ((e - matrixMatrixDef_54 ψ x y) i j)) ∧
      (e - matrixMatrixDef_54 ψ x y).rank < e.rank ∧ (e - matrixMatrixDef_54 ψ x y) *ᵥ x = 0 ∧ (e - matrixMatrixDef_54 ψ x y) *ᵥ y = 0 ∧
      e * (e - matrixMatrixDef_54 ψ x y) = e - matrixMatrixDef_54 ψ x y := by
  classical
  obtain ⟨i0, ideal_zmod_eventually_lem, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i ideal_zmod_eventually_lem
  have hq : (polynomial_rings_eq_lem_5644 : ℚ) ≠ 0 := by positivity
  have core_arithmetic_le_lem_1142 : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, core_arithmetic_exists_lem_828, h_step_hyp_42908, hsum⟩ := sum_ne_zero_lem_66 nn i0 core_arithmetic_le_lem_1142
  have h_diff_hyp_96 : (d : ℚ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, h_step_hyp_37684⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (polynomial_rings_eq_lem_5644 : ℚ) / d * e i ideal_zmod_eventually_lem := by
    intro i; rw [hxd, Int.cast_div (h_step_hyp_42908 i) h_diff_hyp_96, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k ideal_zmod_eventually_lem = e i ideal_zmod_eventually_lem := fun i => by
    have core_arithmetic_eq_lem_23628 := congrFun (congrFun matrix_linear_eq_lem_6442 i) ideal_zmod_eventually_lem
    rwa [Matrix.mul_apply] at core_arithmetic_eq_lem_23628
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have IsConvexMeasureExistsPred82 : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (h_step_hyp_42908 i)]
    exact mul_right_cancel₀ core_arithmetic_exists_lem_828 (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [IsConvexMeasureExistsPred82]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have h_step_hyp_19872 : ∀ i, IsMatrixLinearExistsPred60 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have h_step_hyp_60572 : ∀ i, IsMatrixLinearExistsPred60 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have h_step_hyp_7018 : ∀ i, IsMatrixLinearExistsPred60 (polynomial_rings_eq_lem_5644 * core_arithmetic_exists_lem_182) (y i) := fun i => by
    have h7 := matrix_linear_prop_of_matrix_lem_210 e _ he (matrix_linear_prop_of_matrix_lem_210 ψ⁻¹ a' h2 h_step_hyp_60572) i
    rw [mul_one] at h7
    rw [h_step_hyp_37684]; exact h7
  have h_integrable_hyp_66 : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have h_step_hyp_27780 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ h_integrable_hyp_66
  have h_step_hyp_31734 : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, matrix_linear_eq_lem_6442]
  have h_step_hyp_43492 : e *ᵥ y = y := by rw [h_step_hyp_37684, h_step_hyp_31734]
  have hxy : matrixMatrixDef_246 ψ x y = 1 := by
    rw [h_step_hyp_37684, ← matrix_linear_eq_of_matrix_lem_846 heψ, hex]
    unfold matrixMatrixDef_246
    rw [mulVec_mulVec, h_step_hyp_27780, one_mulVec, hxa]
  have hyx : matrixMatrixDef_246 ψ y x = -1 := by rw [matrix_linear_eq_of_matrix_lem_1114 hψ, hxy]
  have hxx : matrixMatrixDef_246 ψ x x = 0 := matrix_linear_eq_zero_of_matrix_lem_42 hψ x
  have h_step_hyp_19990 : matrixMatrixDef_246 ψ y y = 0 := matrix_linear_eq_zero_of_matrix_lem_42 hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = matrixMatrixDef_54 ψ x y := ⟨_, rfl⟩
  have h_step_hyp_25710 : ∀ v, P *ᵥ v = matrixMatrixDef_246 ψ x v • y - matrixMatrixDef_246 ψ y v • x := fun v => by rw [hP, matrix_linear_eq_of_matrix_lem_556]
  have hPx : P *ᵥ x = x := by rw [h_step_hyp_25710, hxx, hyx]; simp
  have h_step_hyp_38010 : P *ᵥ y = y := by rw [h_step_hyp_25710, hxy, h_step_hyp_19990]; simp
  have h_step_hyp_16154 : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_hyp_25710, mulVec_sub, mulVec_smul, mulVec_smul, hex, h_step_hyp_43492]
  have h_step_hyp_53132 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_hyp_25710, h_step_hyp_25710, ← matrix_linear_eq_of_matrix_lem_846 heψ x v, ← matrix_linear_eq_of_matrix_lem_846 heψ y v, hex, h_step_hyp_43492]
  have h_step_hyp_61524 : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_hyp_25710 v, h_step_hyp_25710, matrix_linear_eq_of_matrix_lem_1394, matrix_linear_eq_of_matrix_lem_1394, hxy, hxx, h_step_hyp_19990, hyx]
    simp
  have h_eq_hyp_4176 : (e - P) * (e - P) = e - P := matrix_linear_eq_of_matrix_lem_540 fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, h_step_hyp_31734, h_step_hyp_16154, h_step_hyp_53132, h_step_hyp_61524]
    abel
  have h_step_hyp_36518 : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have h_step_hyp_29500 : Pᵀ * ψ = ψ * P := matrix_linear_eq_of_matrix_lem_540 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, h_step_hyp_25710 v, hP]
    unfold matrixMatrixDef_54
    rw [vecMul_sub, matrix_eq_lem_1904, matrix_eq_lem_1904, h_step_hyp_36518, h_step_hyp_36518, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold matrixMatrixDef_246
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have h_eq_hyp_7624 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, h_step_hyp_29500]
  have h_step_hyp_46476 : ∀ i j, IsMatrixLinearExistsPred60 (polynomial_rings_eq_lem_5644 * witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold matrixMatrixDef_54
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine matrix_linear_eq_lem_13774 (matrix_linear_eq_lem_5500 ⟨witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182, by ring⟩ (he i j)) (matrix_linear_eq_lem_13774 ?_ ?_)
    · exact matrix_linear_eq_lem_5500 ⟨1, by ring⟩ (matrix_linear_eq_lem_3162 (h_step_hyp_7018 i) (matrix_linear_prop_of_matrix_lem_244 x ψ h_step_hyp_19872 h1 j))
    · exact matrix_linear_eq_lem_5500 ⟨1, by ring⟩ (matrix_linear_eq_lem_3162 (h_step_hyp_19872 i) (matrix_linear_prop_of_matrix_lem_244 y ψ h_step_hyp_7018 h1 j))
  have h_eq_zero_hyp_2 : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have h_eq_zero_hyp_162 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, h_step_hyp_43492, h_step_hyp_38010, sub_self]
  have h_step_hyp_51124 : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, h_step_hyp_31734, h_step_hyp_16154]
  have hee' : e * (e - P) = e - P := matrix_linear_eq_of_matrix_lem_540 fun v => by rw [← mulVec_mulVec, h_step_hyp_51124]
  have hlt : (e - P).rank < e.rank := by
    refine matrix_linear_lt_of_matrix_lem_4 e (e - P) (fun v => ⟨(e - P) *ᵥ v, (h_step_hyp_51124 v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have h_dvd_hyp_98 : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, h_eq_hyp_4176]
    rw [h_eq_zero_hyp_2] at h_dvd_hyp_98
    rw [← h_dvd_hyp_98] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, h_step_hyp_19872, h_step_hyp_7018, hxy, hex, h_step_hyp_43492, h_eq_hyp_4176, h_eq_hyp_7624, h_step_hyp_46476, hlt, h_eq_zero_hyp_2, h_eq_zero_hyp_162, hee'⟩


theorem matrix_linear_prop_of_matrix_det_lem_38 (ψ : Matrix (Fin m) (Fin m) ℚ) (witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 : ℕ) (polynomial_rings_eq_lem_774 : 0 < witt_subspace_eq_lem_336) (norm_le_lem_540 : 0 < core_arithmetic_exists_lem_182) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, IsMatrixLinearExistsPred60 witt_subspace_eq_lem_336 (ψ i j)) (h2 : ∀ i j, IsMatrixLinearExistsPred60 core_arithmetic_exists_lem_182 (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (polynomial_rings_eq_lem_5644 : ℕ), 0 < polynomial_rings_eq_lem_5644 → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, IsMatrixLinearExistsPred60 polynomial_rings_eq_lem_5644 (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, IsMatrixLinearExistsPred60 1 (x l i)) ∧
        (∀ l i, IsMatrixLinearExistsPred60 (polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ n * core_arithmetic_exists_lem_182) (y l i)) ∧
        (∀ l l', matrixMatrixDef_246 ψ (x l) (x l') = 0) ∧ (∀ l l', matrixMatrixDef_246 ψ (y l) (y l') = 0) ∧
        (∀ l l', matrixMatrixDef_246 ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, matrixMatrixDef_54 ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e polynomial_rings_eq_lem_5644 h_step_hyp_14030 hr matrix_linear_eq_lem_6442 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := matrix_linear_eq_of_matrix_det_lem_50 ψ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hψ hd h1 h2 e polynomial_rings_eq_lem_5644 h_step_hyp_14030 matrix_linear_eq_lem_6442 heψ he he0
      omega
  | succ n ih =>
    intro e polynomial_rings_eq_lem_5644 h_step_hyp_14030 hr matrix_linear_eq_lem_6442 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, h_step_hyp_19872, h_step_hyp_7018, hxy, hex, h_step_hyp_43492, h_eq_hyp_4176, h_eq_hyp_7624, h_step_hyp_46476, hlt, h_eq_zero_hyp_2, h_eq_zero_hyp_162, hee'⟩ :=
      matrix_linear_eq_of_matrix_det_lem_50 ψ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hψ hd h1 h2 e polynomial_rings_eq_lem_5644 h_step_hyp_14030 matrix_linear_eq_lem_6442 heψ he he0
    obtain ⟨k, X, Y, h_step_hyp_38152, h_le_hyp_6506, h_step_hyp_30444, h_step_hyp_18690, hXY, heX, h_ideal_eq_hyp_48, hsum⟩ :=
      ih (e - matrixMatrixDef_54 ψ x y) (polynomial_rings_eq_lem_5644 * witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) (by positivity) (by omega) h_eq_hyp_4176 h_eq_hyp_7624 h_step_hyp_46476
    have h_eq_hyp_5628 : ∀ u v, (e - matrixMatrixDef_54 ψ x y) *ᵥ u = 0 → (e - matrixMatrixDef_54 ψ x y) *ᵥ v = v → matrixMatrixDef_246 ψ u v = 0 :=
      fun u v hu core_arithmetic_eq_lem_15176 => by rw [← core_arithmetic_eq_lem_15176, ← matrix_linear_eq_of_matrix_lem_846 h_eq_hyp_7624, hu, matrix_sum_eq_zero_lem_12]
    have h_step_hyp_3520 : ∀ u v, (e - matrixMatrixDef_54 ψ x y) *ᵥ u = 0 → (e - matrixMatrixDef_54 ψ x y) *ᵥ v = v → matrixMatrixDef_246 ψ v u = 0 :=
      fun u v hu core_arithmetic_eq_lem_15176 => by rw [matrix_linear_eq_of_matrix_lem_1114 hψ, h_eq_hyp_5628 u v hu core_arithmetic_eq_lem_15176, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_step_hyp_19872
      · simpa using h_step_hyp_38152 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using matrix_linear_eq_lem_5500 ⟨(witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ (n + 1), by ring⟩ (h_step_hyp_7018 i)
      · intro i
        simpa using matrix_linear_eq_lem_5500 ⟨1, by ring⟩ (h_le_hyp_6506 l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using matrix_linear_eq_zero_of_matrix_lem_42 hψ x
      · simpa using h_eq_hyp_5628 x (X l') h_eq_zero_hyp_2 (heX l')
      · simpa using h_step_hyp_3520 x (X l) h_eq_zero_hyp_2 (heX l)
      · simpa using h_step_hyp_30444 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using matrix_linear_eq_zero_of_matrix_lem_42 hψ y
      · simpa using h_eq_hyp_5628 y (Y l') h_eq_zero_hyp_162 (h_ideal_eq_hyp_48 l')
      · simpa using h_step_hyp_3520 y (Y l) h_eq_zero_hyp_162 (h_ideal_eq_hyp_48 l)
      · simpa using h_step_hyp_18690 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using h_eq_hyp_5628 x (Y l') h_eq_zero_hyp_2 (h_ideal_eq_hyp_48 l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using h_step_hyp_3520 y (X l) h_eq_zero_hyp_162 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_step_hyp_43492
      · simp only [Fin.cons_succ]
        rw [← h_ideal_eq_hyp_48 l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem matrix_linear_eq_of_matrix_lem_1060 {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = matrixMatrixDef_246 ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matrixMatrixDef_246, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end h_step_hyp_23312

theorem matrix_linear_eq_lem_13986 : IsMvpolyPolyAbsExistsPred12 := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd h_step_hyp_15252 h_step_hyp_29376 heB matrix_linear_eq_lem_6442 heψ hr
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, h_step_hyp_23414, h_step_hyp_38960⟩ := h_step_hyp_15252
  obtain ⟨core_arithmetic_exists_lem_182, norm_le_lem_540, h_le_hyp_14994, h_nat_deg_hyp_84⟩ := h_step_hyp_29376
  obtain ⟨polynomial_rings_eq_lem_5644, h_step_hyp_14030, h_step_hyp_59472, h_step_hyp_33524⟩ := heB
  have h1 : ∀ i j, IsMatrixLinearExistsPred60 witt_subspace_eq_lem_336 (ψ i j) := fun i j => matrix_linear_eq_lem_3374 (h_step_hyp_38960 i j)
  have h2 : ∀ i j, IsMatrixLinearExistsPred60 core_arithmetic_exists_lem_182 (ψ⁻¹ i j) := fun i j => matrix_linear_eq_lem_3374 (h_nat_deg_hyp_84 i j)
  have he : ∀ i j, IsMatrixLinearExistsPred60 polynomial_rings_eq_lem_5644 (e i j) := fun i j => matrix_linear_eq_lem_3374 (h_step_hyp_33524 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_step_hyp_19990, hxy, hex, h_step_hyp_43492, hsum⟩ :=
    matrix_linear_prop_of_matrix_det_lem_38 ψ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 polynomial_rings_eq_lem_774 norm_le_lem_540 hψ hd h1 h2 m e polynomial_rings_eq_lem_5644 h_step_hyp_14030 hrm matrix_linear_eq_lem_6442 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_step_hyp_13094 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, matrix_sum_eq_lem_176, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_step_hyp_19990]
    · rw [matrix_linear_eq_of_matrix_lem_1114 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_step_hyp_13280 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixMatrixDef_54, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_step_hyp_36580 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have matrix_eq_zero_lem_168 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [matrix_eq_zero_lem_168]
    ext a b
    rw [matrix_linear_eq_of_matrix_lem_1060]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_step_hyp_19990 l l'
    · rw [matrix_linear_eq_of_matrix_lem_1114 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_step_hyp_13094, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_step_hyp_13094, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_step_hyp_13280]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have matrix_linear_le_lem_238 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_step_hyp_13280]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_mem_hyp_2086 : 0 < polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 := by positivity
  have h_step_hyp_45578 : polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 ≤ (B + 2) ^ (2 * m + 3) := by
    calc polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182 * witt_subspace_eq_lem_336 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_step_hyp_13094, h_step_hyp_13280, h_step_hyp_36580, ⟨_, h_mem_hyp_2086, h_step_hyp_45578, fun a j => ?_⟩, ⟨_, h_mem_hyp_2086, h_step_hyp_45578, fun i a => ?_⟩⟩
  · apply matrix_linear_dvd_lem_30 h_mem_hyp_2086
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact matrix_linear_eq_lem_5500 ⟨polynomial_rings_eq_lem_5644 * (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) ^ m * core_arithmetic_exists_lem_182, by ring⟩ (matrix_linear_prop_of_matrix_lem_244 (x l) ψ (hxi l) h1 j)
    · exact matrix_linear_eq_lem_8264 (matrix_linear_prop_of_matrix_lem_244 (y l) ψ (hyi l) h1 j)
  · apply matrix_linear_dvd_lem_30 h_mem_hyp_2086
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact matrix_linear_eq_lem_5500 ⟨witt_subspace_eq_lem_336, rfl⟩ (hyi l i)
    · exact matrix_linear_eq_lem_5500 (one_dvd _) (hxi l i)

end PureShimura.CoreArithmeticNs3740
