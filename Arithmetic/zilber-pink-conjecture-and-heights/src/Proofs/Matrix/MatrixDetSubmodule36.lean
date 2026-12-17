import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet193

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_10278
open Matrix

section h_step_20633
variable {m : ℕ}

def auxDef_1671 (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem aux_lem_7966 {q : ℕ} {a : ℚ} (h : a.den ∣ q) : auxDef_1671 q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem aux_lem_11231 {q : ℕ} {a : ℚ} (hq : 0 < q) (h : auxDef_1671 q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem aux_lem_22935 {q : ℕ} {a b : ℚ} (ha : auxDef_1671 q a) (hb : auxDef_1671 q b) : auxDef_1671 q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem aux_lem_32699 {q : ℕ} {a b : ℚ} (ha : auxDef_1671 q a) (hb : auxDef_1671 q b) : auxDef_1671 q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem aux_lem_19542 {q : ℕ} {a : ℚ} (ha : auxDef_1671 q a) : auxDef_1671 q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem aux_lem_7598 {p r : ℕ} {a b : ℚ} (ha : auxDef_1671 p a) (hb : auxDef_1671 r b) : auxDef_1671 (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem aux_lem_13081 {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : auxDef_1671 p a) : auxDef_1671 r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem sum_lem_248 {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, auxDef_1671 q (f i)) : auxDef_1671 q (∑ i, f i) :=
  Finset.sum_induction f (auxDef_1671 q) (fun _ _ => aux_lem_22935) ⟨0, by simp⟩ (fun i _ => h i)

theorem of_matrix_lem_275 {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, auxDef_1671 p (A i j)) (aux_sym_6589 : ∀ i, auxDef_1671 r (v i)) (i : Fin m) : auxDef_1671 (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_lem_248 _ fun j => aux_lem_7598 (hA i j) (aux_sym_6589 j)

theorem of_matrix_lem_317 {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (aux_sym_6589 : ∀ i, auxDef_1671 r (v i)) (hA : ∀ i j, auxDef_1671 p (A i j)) (j : Fin m) : auxDef_1671 (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact sum_lem_248 _ fun i => aux_lem_7598 (aux_sym_6589 i) (hA i j)

def matrixDef_302 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem eq_of_matrix_lem_726 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    matrixDef_302 ψ u v = - matrixDef_302 ψ v u := by
  unfold matrixDef_302
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem eq_zero_of_matrix_lem_23 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : matrixDef_302 ψ u u = 0 := by
  have := eq_of_matrix_lem_726 hψ u u; linarith

theorem eq_of_matrix_lem_556 {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    matrixDef_302 ψ (e *ᵥ u) v = matrixDef_302 ψ u (e *ᵥ v) := by
  unfold matrixDef_302
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem eq_of_matrix_lem_919 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    matrixDef_302 ψ u (a • v - b • w) = a * matrixDef_302 ψ u v - b * matrixDef_302 ψ u w := by
  simp [matrixDef_302, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem eq_zero_of_matrix_lem_47 (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : matrixDef_302 ψ 0 v = 0 := by
  simp [matrixDef_302]

theorem sum_eq_of_matrix_lem_68 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = matrixDef_302 ψ u v := by
  unfold matrixDef_302; rw [dotProduct_mulVec]; rfl

def matrixDef_44 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem aux_eq_lem_680 (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_10254 (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_matrix_lem_358 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    matrixDef_44 ψ x y *ᵥ v = matrixDef_302 ψ x v • y - matrixDef_302 ψ y v • x := by
  unfold matrixDef_44 matrixDef_302
  rw [sub_mulVec, aux_eq_lem_680, aux_eq_lem_680, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem eq_of_matrix_lem_350 {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem lt_of_matrix_lem_7 (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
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

theorem sum_ne_zero_lem_19 (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have h_step_37899 : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, h_step_37899, by simpa [smul_eq_mul] using hc⟩
  have h4 := h_step_37899 i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem eq_zero_of_matrix_det_lem_8 (ψ : Matrix (Fin m) (Fin m) ℚ) (aux_sym_1323 aux_sym_1492 : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, auxDef_1671 aux_sym_1323 (ψ i j)) (h2 : ∀ i j, auxDef_1671 aux_sym_1492 (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (aux_sym_8398 : ℕ) (h_step_12378 : 0 < aux_sym_8398) (aux_sym_5187 : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, auxDef_1671 aux_sym_8398 (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, auxDef_1671 1 (x i)) ∧ (∀ i, auxDef_1671 (aux_sym_8398 * aux_sym_1492) (y i)) ∧ matrixDef_302 ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - matrixDef_44 ψ x y) * (e - matrixDef_44 ψ x y) = e - matrixDef_44 ψ x y ∧
      (e - matrixDef_44 ψ x y)ᵀ * ψ = ψ * (e - matrixDef_44 ψ x y) ∧
      (∀ i j, auxDef_1671 (aux_sym_8398 * aux_sym_1323 * aux_sym_1492) ((e - matrixDef_44 ψ x y) i j)) ∧
      (e - matrixDef_44 ψ x y).rank < e.rank ∧ (e - matrixDef_44 ψ x y) *ᵥ x = 0 ∧ (e - matrixDef_44 ψ x y) *ᵥ y = 0 ∧
      e * (e - matrixDef_44 ψ x y) = e - matrixDef_44 ψ x y := by
  classical
  obtain ⟨i0, aux_sym_3336, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i aux_sym_3336
  have hq : (aux_sym_8398 : ℚ) ≠ 0 := by positivity
  have aux_sym_1930 : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, aux_sym_6653, h_step_37899, hsum⟩ := sum_ne_zero_lem_19 nn i0 aux_sym_1930
  have h_step_49406 : (d : ℚ) ≠ 0 := by exact_mod_cast aux_sym_6653
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, h_step_33282⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (aux_sym_8398 : ℚ) / d * e i aux_sym_3336 := by
    intro i; rw [hxd, Int.cast_div (h_step_37899 i) h_step_49406, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k aux_sym_3336 = e i aux_sym_3336 := fun i => by
    have aux_sym_10106 := congrFun (congrFun aux_sym_5187 i) aux_sym_3336
    rwa [Matrix.mul_apply] at aux_sym_10106
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have aux_sym_5944 : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (h_step_37899 i)]
    exact mul_right_cancel₀ aux_sym_6653 (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [aux_sym_5944]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have h_step_17582 : ∀ i, auxDef_1671 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have h_step_53615 : ∀ i, auxDef_1671 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have h_step_6147 : ∀ i, auxDef_1671 (aux_sym_8398 * aux_sym_1492) (y i) := fun i => by
    have h7 := of_matrix_lem_275 e _ he (of_matrix_lem_275 ψ⁻¹ a' h2 h_step_53615) i
    rw [mul_one] at h7
    rw [h_step_33282]; exact h7
  have h_step_23711 : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have h_step_24561 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ h_step_23711
  have h_step_27983 : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, aux_sym_5187]
  have h_step_38403 : e *ᵥ y = y := by rw [h_step_33282, h_step_27983]
  have hxy : matrixDef_302 ψ x y = 1 := by
    rw [h_step_33282, ← eq_of_matrix_lem_556 heψ, hex]
    unfold matrixDef_302
    rw [mulVec_mulVec, h_step_24561, one_mulVec, hxa]
  have hyx : matrixDef_302 ψ y x = -1 := by rw [eq_of_matrix_lem_726 hψ, hxy]
  have hxx : matrixDef_302 ψ x x = 0 := eq_zero_of_matrix_lem_23 hψ x
  have h_step_17688 : matrixDef_302 ψ y y = 0 := eq_zero_of_matrix_lem_23 hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = matrixDef_44 ψ x y := ⟨_, rfl⟩
  have h_step_22719 : ∀ v, P *ᵥ v = matrixDef_302 ψ x v • y - matrixDef_302 ψ y v • x := fun v => by rw [hP, eq_of_matrix_lem_358]
  have hPx : P *ᵥ x = x := by rw [h_step_22719, hxx, hyx]; simp
  have h_step_33559 : P *ᵥ y = y := by rw [h_step_22719, hxy, h_step_17688]; simp
  have h_step_14241 : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_22719, mulVec_sub, mulVec_smul, mulVec_smul, hex, h_step_38403]
  have h_step_47041 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_22719, h_step_22719, ← eq_of_matrix_lem_556 heψ x v, ← eq_of_matrix_lem_556 heψ y v, hex, h_step_38403]
  have h_step_54444 : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_step_22719 v, h_step_22719, eq_of_matrix_lem_919, eq_of_matrix_lem_919, hxy, hxx, h_step_17688, hyx]
    simp
  have h_step_23684 : (e - P) * (e - P) = e - P := eq_of_matrix_lem_350 fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, h_step_27983, h_step_14241, h_step_47041, h_step_54444]
    abel
  have h_step_32227 : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have h_step_26073 : Pᵀ * ψ = ψ * P := eq_of_matrix_lem_350 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, h_step_22719 v, hP]
    unfold matrixDef_44
    rw [vecMul_sub, aux_eq_lem_10254, aux_eq_lem_10254, h_step_32227, h_step_32227, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold matrixDef_302
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have h_step_43711 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, h_step_26073]
  have h_step_41048 : ∀ i j, auxDef_1671 (aux_sym_8398 * aux_sym_1323 * aux_sym_1492) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold matrixDef_44
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine aux_lem_32699 (aux_lem_13081 ⟨aux_sym_1323 * aux_sym_1492, by ring⟩ (he i j)) (aux_lem_32699 ?_ ?_)
    · exact aux_lem_13081 ⟨1, by ring⟩ (aux_lem_7598 (h_step_6147 i) (of_matrix_lem_317 x ψ h_step_17582 h1 j))
    · exact aux_lem_13081 ⟨1, by ring⟩ (aux_lem_7598 (h_step_17582 i) (of_matrix_lem_317 y ψ h_step_6147 h1 j))
  have h_step_138 : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have h_step_55343 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, h_step_38403, h_step_33559, sub_self]
  have h_step_45270 : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, h_step_27983, h_step_14241]
  have hee' : e * (e - P) = e - P := eq_of_matrix_lem_350 fun v => by rw [← mulVec_mulVec, h_step_45270]
  have hlt : (e - P).rank < e.rank := by
    refine lt_of_matrix_lem_7 e (e - P) (fun v => ⟨(e - P) *ᵥ v, (h_step_45270 v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have h_step_21241 : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, h_step_23684]
    rw [h_step_138] at h_step_21241
    rw [← h_step_21241] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, h_step_17582, h_step_6147, hxy, hex, h_step_38403, h_step_23684, h_step_43711, h_step_41048, hlt, h_step_138, h_step_55343, hee'⟩


theorem matrix_sum_eq_zero_of_det_lem (ψ : Matrix (Fin m) (Fin m) ℚ) (aux_sym_1323 aux_sym_1492 : ℕ) (aux_sym_1386 : 0 < aux_sym_1323) (aux_sym_5010 : 0 < aux_sym_1492) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, auxDef_1671 aux_sym_1323 (ψ i j)) (h2 : ∀ i j, auxDef_1671 aux_sym_1492 (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (aux_sym_8398 : ℕ), 0 < aux_sym_8398 → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, auxDef_1671 aux_sym_8398 (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, auxDef_1671 1 (x l i)) ∧
        (∀ l i, auxDef_1671 (aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ n * aux_sym_1492) (y l i)) ∧
        (∀ l l', matrixDef_302 ψ (x l) (x l') = 0) ∧ (∀ l l', matrixDef_302 ψ (y l) (y l') = 0) ∧
        (∀ l l', matrixDef_302 ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, matrixDef_44 ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e aux_sym_8398 h_step_12378 hr aux_sym_5187 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := eq_zero_of_matrix_det_lem_8 ψ aux_sym_1323 aux_sym_1492 hψ hd h1 h2 e aux_sym_8398 h_step_12378 aux_sym_5187 heψ he he0
      omega
  | succ n ih =>
    intro e aux_sym_8398 h_step_12378 hr aux_sym_5187 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, h_step_17582, h_step_6147, hxy, hex, h_step_38403, h_step_23684, h_step_43711, h_step_41048, hlt, h_step_138, h_step_55343, hee'⟩ :=
      eq_zero_of_matrix_det_lem_8 ψ aux_sym_1323 aux_sym_1492 hψ hd h1 h2 e aux_sym_8398 h_step_12378 aux_sym_5187 heψ he he0
    obtain ⟨k, X, Y, h_step_33693, h_step_23325, h_step_26865, h_step_16517, hXY, heX, h_step_52113, hsum⟩ :=
      ih (e - matrixDef_44 ψ x y) (aux_sym_8398 * aux_sym_1323 * aux_sym_1492) (by positivity) (by omega) h_step_23684 h_step_43711 h_step_41048
    have h_step_32370 : ∀ u v, (e - matrixDef_44 ψ x y) *ᵥ u = 0 → (e - matrixDef_44 ψ x y) *ᵥ v = v → matrixDef_302 ψ u v = 0 :=
      fun u v hu aux_sym_6589 => by rw [← aux_sym_6589, ← eq_of_matrix_lem_556 h_step_43711, hu, eq_zero_of_matrix_lem_47]
    have h_step_3094 : ∀ u v, (e - matrixDef_44 ψ x y) *ᵥ u = 0 → (e - matrixDef_44 ψ x y) *ᵥ v = v → matrixDef_302 ψ v u = 0 :=
      fun u v hu aux_sym_6589 => by rw [eq_of_matrix_lem_726 hψ, h_step_32370 u v hu aux_sym_6589, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_step_17582
      · simpa using h_step_33693 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using aux_lem_13081 ⟨(aux_sym_1323 * aux_sym_1492) ^ (n + 1), by ring⟩ (h_step_6147 i)
      · intro i
        simpa using aux_lem_13081 ⟨1, by ring⟩ (h_step_23325 l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using eq_zero_of_matrix_lem_23 hψ x
      · simpa using h_step_32370 x (X l') h_step_138 (heX l')
      · simpa using h_step_3094 x (X l) h_step_138 (heX l)
      · simpa using h_step_26865 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using eq_zero_of_matrix_lem_23 hψ y
      · simpa using h_step_32370 y (Y l') h_step_55343 (h_step_52113 l')
      · simpa using h_step_3094 y (Y l) h_step_55343 (h_step_52113 l)
      · simpa using h_step_16517 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using h_step_32370 x (Y l') h_step_138 (h_step_52113 l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using h_step_3094 y (X l) h_step_55343 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_step_38403
      · simp only [Fin.cons_succ]
        rw [← h_step_52113 l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem eq_of_matrix_lem_688 {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = matrixDef_302 ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matrixDef_302, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end h_step_20633

theorem aux_lem_33118 : auxDef_3028 := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd h_step_13476 h_step_25946 heB aux_sym_5187 heψ hr
  obtain ⟨aux_sym_1323, aux_sym_1386, h_step_20724, h_step_34426⟩ := h_step_13476
  obtain ⟨aux_sym_1492, aux_sym_5010, h_step_54457, h_step_54934⟩ := h_step_25946
  obtain ⟨aux_sym_8398, h_step_12378, h_step_52618, h_step_29518⟩ := heB
  have h1 : ∀ i j, auxDef_1671 aux_sym_1323 (ψ i j) := fun i j => aux_lem_7966 (h_step_34426 i j)
  have h2 : ∀ i j, auxDef_1671 aux_sym_1492 (ψ⁻¹ i j) := fun i j => aux_lem_7966 (h_step_54934 i j)
  have he : ∀ i j, auxDef_1671 aux_sym_8398 (e i j) := fun i j => aux_lem_7966 (h_step_29518 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_step_17688, hxy, hex, h_step_38403, hsum⟩ :=
    matrix_sum_eq_zero_of_det_lem ψ aux_sym_1323 aux_sym_1492 aux_sym_1386 aux_sym_5010 hψ hd h1 h2 m e aux_sym_8398 h_step_12378 hrm aux_sym_5187 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_step_11541 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sum_eq_of_matrix_lem_68, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_step_17688]
    · rw [eq_of_matrix_lem_726 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_step_11716 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixDef_44, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_step_32283 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have aux_sym_5952 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [aux_sym_5952]
    ext a b
    rw [eq_of_matrix_lem_688]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_step_17688 l l'
    · rw [eq_of_matrix_lem_726 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_step_11541, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_step_11541, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_step_11716]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have aux_sym_1252 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_step_11716]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_step_27044 : 0 < aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 := by positivity
  have h_step_40234 : aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 ≤ (B + 2) ^ (2 * m + 3) := by
    calc aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492 * aux_sym_1323 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_step_11541, h_step_11716, h_step_32283, ⟨_, h_step_27044, h_step_40234, fun a j => ?_⟩, ⟨_, h_step_27044, h_step_40234, fun i a => ?_⟩⟩
  · apply aux_lem_11231 h_step_27044
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact aux_lem_13081 ⟨aux_sym_8398 * (aux_sym_1323 * aux_sym_1492) ^ m * aux_sym_1492, by ring⟩ (of_matrix_lem_317 (x l) ψ (hxi l) h1 j)
    · exact aux_lem_19542 (of_matrix_lem_317 (y l) ψ (hyi l) h1 j)
  · apply aux_lem_11231 h_step_27044
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact aux_lem_13081 ⟨aux_sym_1323, rfl⟩ (hyi l i)
    · exact aux_lem_13081 (one_dvd _) (hxi l i)

end aux_sym_6671.aux_sym_10278
