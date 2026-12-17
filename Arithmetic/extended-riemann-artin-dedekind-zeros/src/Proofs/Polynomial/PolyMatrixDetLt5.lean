module

public import Proofs.Measure.MeasurePolyMatrix5

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs231
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem lt_of_poly_lem_9 {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem lt_of_poly_lem_2 {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact lt_of_poly_lem_9 (h hf)

theorem lt_of_poly_lem {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine lt_of_poly_lem_2 fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem poly_lt_lem_14 {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  lt_of_poly_lem_9 (by rw [natDegree_X_pow]; exact h)

theorem poly_le_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (polyMatrixDef_9 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem poly_le_of_matrix_lem_3 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (polyMatrixDef_9 g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (poly_le_of_matrix_lem_2 g i)

def aux_decl_33 (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := polyMatrixDef_9 g 0 ^ j * polyMatrixDef_9 g 1 ^ (e - 1 - j)

theorem lt_of_matrix_lem_9 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (polyMatrixDef_9 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  lt_of_poly_lem_9 ((poly_le_of_matrix_lem_3 g 1 _).trans_lt (by omega))

theorem lt_of_matrix_lem_6 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (aux_decl_33 g e j).degree < e :=
  lt_of_poly_lem (poly_le_of_matrix_lem_3 g 0 j) (lt_of_matrix_lem_9 g h) (by omega)

theorem sum_eq_of_poly_matrix_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • aux_decl_33 g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, matrixDef_277, aux_decl_33, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((lt_of_matrix_lem_6 g j.2).trans_le hn)]

def aux_sym_317 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def polyMatrixLinearMapDef (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem aux_lem_428 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : aux_sym_317 e (c • f) w = c • aux_sym_317 e f w := by
  funext r
  simp [aux_sym_317, mul_smul]

theorem sum_eq_of_poly_finset_lem_4 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    aux_sym_317 e (∑ j ∈ s, f j) w = ∑ j ∈ s, aux_sym_317 e (f j) w := by
  funext r
  simp [aux_sym_317, finsetSum_coeff, Finset.sum_smul]

theorem linear_map_eq_of_poly_lem (u : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 u e e' = polyMatrixLinearMapDef (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_sum_eq_of_poly_lem_3 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem eq_of_poly_linear_map_lem_4 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    aux_sym_47 M.W (polyMatrixLinearMapDef T e e') (aux_sym_317 e f w) = aux_sym_317 e' (T f) w := by
  funext r
  simp only [aux_sym_9294, polyMatrixLinearMapDef, aux_sym_317, smul_smul, ← Finset.sum_smul, coeff_sum_eq_of_poly_lem_3 T hf]

theorem eq_of_poly_linear_map_lem_3 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    polyMatrixLinearMapDef S e' e'' * polyMatrixLinearMapDef T e e' = polyMatrixLinearMapDef (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, polyMatrixLinearMapDef, LinearMap.comp_apply]
  exact coeff_sum_eq_of_poly_lem_3 S (h i i.2) r

theorem eq_of_poly_linear_map_lem_6 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (polyMatrixLinearMapDef T e e')).map (polyMatrixLinearMapDef S e' e'') = A.map (polyMatrixLinearMapDef (S ∘ₗ T) e e'') := by
  rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_linear_map_lem_3 S T e'' h]

theorem eq_of_poly_lem_9 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (polyMatrixCoeffDef_3 u e e')).map (polyMatrixCoeffDef_3 v e' e'') = A.map (polyMatrixCoeffDef_3 (v * u) e e'') := by
  simp only [linear_map_eq_of_poly_lem]
  rw [eq_of_poly_linear_map_lem_6 _ _ e'' fun i hi => lt_of_poly_lem le_rfl (poly_lt_lem_14 hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem poly_linear_map_eq_lem (e : ℕ) : polyMatrixLinearMapDef (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [polyMatrixLinearMapDef, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem sum_eq_of_poly_linear_map_lem {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    polyMatrixLinearMapDef (∑ j ∈ s, T j) e e' = ∑ j ∈ s, polyMatrixLinearMapDef (T j) e e' := by
  ext r i
  simp [polyMatrixLinearMapDef, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem sum_eq_of_finset_lem_37 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    aux_sym_47 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, aux_sym_47 M.W (t j) x := by
  ext k
  simp only [aux_sym_9294, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_12 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    aux_sym_47 M.W (matrixDef_277 g e) x = ∑ i : Fin e, aux_sym_317 e (aux_decl_33 g e i) (x i) := by
  funext r
  rw [aux_sym_9294, Finset.sum_apply]
  rfl

def aux_sym_140 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (aux_sym_3244 fun j : Fin e => A j).map (matrixDef_277 g e)

theorem aux_eq_lem_9544 (A : ℕ → M.Sub Unit) (e : ℕ) : aux_sym_140 1 A e = aux_sym_3244 fun j : Fin e => A j := by
  simp only [aux_sym_140, matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]

theorem mem_of_matrix_lem_17 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : aux_sym_317 e (aux_decl_33 g e j) w ∈ (aux_sym_140 g A e).1 := by
  classical
  rw [aux_sym_140, AuxStruct26.Sub.aux_sym_206]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (aux_iff_lem_857 _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [sum_eq_of_matrix_lem_12, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [aux_sym_317, Pi.single_eq_of_ne hi]

theorem mem_of_poly_matrix_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    aux_sym_317 e (polyMatrixDef_9 g 0 ^ i * f) w ∈ (aux_sym_140 g A e).1 := by
  obtain ⟨c, rfl⟩ := sum_eq_of_poly_matrix_lem hg hf
  rw [Finset.mul_sum, sum_eq_of_poly_finset_lem_4]
  refine (aux_sym_140 g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : polyMatrixDef_9 g 0 ^ i * (c k • aux_decl_33 g (e - i) k) = c k • aux_decl_33 g e (i + k) := by
    simp only [mul_smul_comm, aux_decl_33, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, aux_lem_428]
  exact (aux_sym_140 g A e).1.smul_mem _ (mem_of_matrix_lem_17 g A hk (hw _ (Nat.le_add_right i k)))

theorem le_of_poly_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → aux_sym_317 e' (T (aux_decl_33 g e i)) w ∈ B.1) :
    (aux_sym_140 g A e).map (polyMatrixLinearMapDef T e e') ≤ B := by
  rw [aux_sym_140, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10662, sum_eq_of_matrix_lem_12, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [eq_of_poly_linear_map_lem_4 T e' (lt_of_matrix_lem_6 g i.2)]
  exact h i i.2 _ ((aux_iff_lem_857 _ x).1 hx i)

theorem le_of_poly_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (aux_decl_33 g e i) = polyMatrixDef_9 g' 0 ^ σ i * f) :
    (aux_sym_140 g A e).map (polyMatrixLinearMapDef T e e') ≤ aux_sym_140 g' A' e' := by
  refine le_of_poly_matrix_lem g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact mem_of_poly_matrix_lem hg' A' (fun r hr => AuxStruct26.Sub.aux_iff_lem_16.1 (hA i r hr) hw) hf

private theorem poly_eq_lem_158 (e : ℕ) : polyMatrixCoeffDef_3 (1 : K[X]) e e = 1 := by
  rw [linear_map_eq_of_poly_lem, LinearMap.mulLeft_one, poly_linear_map_eq_lem]

private theorem le_of_poly_lem_42 {a : AuxStruct302 M} {v : K[X]} (aux_sym_6589 : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (polyMatrixCoeffDef_3 v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (polyMatrixCoeffDef_3 (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, poly_eq_lem_158, AuxStruct26.Sub.aux_lem_78]
  | succ d ih =>
    have := natDegree_pow_le_of_le d aux_sym_6589
    rw [pow_succ', ← eq_of_poly_lem_9 (e' := e + d) _ _ _ (by omega)]
    exact (AuxStruct26.Sub.aux_lem_91 _ ih).trans (h _)

theorem aux_le_lem_1308 {a : AuxStruct302 M} (h : a.AuxNs387) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (polyMatrixCoeffDef_3 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using le_of_poly_lem_42 (v := 1) (by simp) (fun n => by simpa [aux_sym_1805] using h 0 1 n) e d

theorem aux_le_lem_8900 {a : AuxStruct302 M} (h : a.AuxNs387) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (polyMatrixCoeffDef_3 (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← eq_of_poly_lem_9 (e' := e + i) _ _ _ (by simp)]
  exact (AuxStruct26.Sub.aux_lem_91 _ (le_of_poly_lem_42 natDegree_X_le
    (fun n => by simpa [aux_sym_1805] using h 1 0 n) e i)).trans (aux_le_lem_1308 h he)

theorem le_of_poly_lem_45 {a : AuxStruct302 M} (h : a.AuxNs387) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (polyMatrixCoeffDef_3 u e e') ≤ a e' := by
  have h_step_31253 : polyMatrixCoeffDef_3 u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • polyMatrixCoeffDef_3 (X ^ k) e e' := by
    ext r i
    simp only [polyMatrixCoeffDef_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, h_step_31253, sum_eq_of_finset_lem_37]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [aux_eq_lem_12521]
  refine (a e').1.smul_mem _
    (AuxStruct26.Sub.aux_iff_lem_16.1 (aux_le_lem_8900 h k ?_) (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end AuxNs231
end aux_sym_10033
end aux_sym_4249
