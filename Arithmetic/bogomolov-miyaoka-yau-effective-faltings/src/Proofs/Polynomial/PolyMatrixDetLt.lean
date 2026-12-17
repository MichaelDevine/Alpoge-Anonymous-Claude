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
  · exact WithBot.bot_lt_coe e
  · exact lt_of_poly_lem_9 (h hf)

theorem lt_of_poly_lem {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := lt_of_poly_lem_2 fun aux_sym_8036 => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul aux_sym_8036)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem poly_lt_lem_14 {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := lt_of_poly_lem_9 (by simpa using h)

theorem poly_le_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (polyMatrixDef_9 g i).natDegree ≤ 1 := natDegree_linear_le

theorem poly_le_of_matrix_lem_3 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (polyMatrixDef_9 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (poly_le_of_matrix_lem_2 g i)

def aux_decl_33 (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := polyMatrixDef_9 g 0 ^ j * polyMatrixDef_9 g 1 ^ (e - 1 - j)

theorem lt_of_matrix_lem_9 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (polyMatrixDef_9 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  lt_of_poly_lem_9 (by have := poly_le_of_matrix_lem_3 g 1 (e - 1 - j); omega)

theorem lt_of_matrix_lem_6 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (aux_decl_33 g e j).degree < e :=
  lt_of_poly_lem (poly_le_of_matrix_lem_3 g 0 j) (lt_of_matrix_lem_9 g h) (by omega)

theorem sum_eq_of_poly_matrix_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • aux_decl_33 g e j := by
  have hu : IsUnit (matrixDef_277 g e).det := (det_ne_zero_of_matrix_lem_22 hg e).isUnit
  refine ⟨(matrixDef_277 g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (matrixDef_277 g e).mulVec ((matrixDef_277 g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [matrixDef_277, aux_decl_33, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (lt_of_matrix_lem_6 g j.2) n hn, smul_zero]).symm

def aux_sym_317 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def polyMatrixLinearMapDef (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem aux_lem_428 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : aux_sym_317 e (c • f) w = c • aux_sym_317 e f w := by
  funext r; simp [aux_sym_317, mul_smul]
theorem sum_eq_of_poly_finset_lem_4 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    aux_sym_317 e (∑ j ∈ s, f j) w = ∑ j ∈ s, aux_sym_317 e (f j) w := by
  funext r; simp [aux_sym_317, finsetSum_coeff, Finset.sum_smul]

theorem linear_map_eq_of_poly_lem (u : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 u e e' = polyMatrixLinearMapDef (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_sum_eq_of_poly_lem_3 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem eq_of_poly_linear_map_lem_4 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    aux_sym_47 M.W (polyMatrixLinearMapDef T e e') (aux_sym_317 e f w) = aux_sym_317 e' (T f) w := by
  funext r
  simp only [aux_sym_9294, polyMatrixLinearMapDef, aux_sym_317, ← mul_smul, ← Finset.sum_smul, coeff_sum_eq_of_poly_lem_3 T hf]

theorem eq_of_poly_linear_map_lem_3 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    polyMatrixLinearMapDef S e' e'' * polyMatrixLinearMapDef T e e' = polyMatrixLinearMapDef (S ∘ₗ T) e e'' := by
  ext r i
  exact coeff_sum_eq_of_poly_lem_3 S (h i i.2) r

theorem eq_of_poly_linear_map_lem_6 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (polyMatrixLinearMapDef T e e')).map (polyMatrixLinearMapDef S e' e'') = A.map (polyMatrixLinearMapDef (S ∘ₗ T) e e'') := by
  rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_linear_map_lem_3 S T e'' h]

theorem eq_of_poly_lem_9 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (polyMatrixCoeffDef_3 u e e')).map (polyMatrixCoeffDef_3 v e' e'') = A.map (polyMatrixCoeffDef_3 (v * u) e e'') := by
  rw [linear_map_eq_of_poly_lem, linear_map_eq_of_poly_lem, linear_map_eq_of_poly_lem, eq_of_poly_linear_map_lem_6 _ _ _ fun i hi => lt_of_poly_lem le_rfl (poly_lt_lem_14 hi) h,
    LinearMap.mulLeft_mul]

theorem poly_linear_map_eq_lem (e : ℕ) : polyMatrixLinearMapDef (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [polyMatrixLinearMapDef, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem sum_eq_of_poly_linear_map_lem {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    polyMatrixLinearMapDef (∑ j ∈ s, T j) e e' = ∑ j ∈ s, polyMatrixLinearMapDef (T j) e e' := by
  ext r i
  simp [polyMatrixLinearMapDef, finsetSum_coeff, Matrix.sum_apply]

theorem sum_eq_of_finset_lem_37 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    aux_sym_47 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, aux_sym_47 M.W (t j) x := by
  funext r
  simp only [aux_sym_9294, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_12 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    aux_sym_47 M.W (matrixDef_277 g e) x = ∑ i : Fin e, aux_sym_317 e (aux_decl_33 g e i) (x i) := by
  funext r
  simp only [aux_sym_9294, Finset.sum_apply]
  rfl

def aux_sym_140 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (aux_sym_3244 fun j : Fin e => A j).map (matrixDef_277 g e)

theorem aux_eq_lem_9544 (A : ℕ → M.Sub Unit) (e : ℕ) : aux_sym_140 1 A e = aux_sym_3244 fun j : Fin e => A j := by
  rw [aux_sym_140, matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]

theorem mem_of_matrix_lem_17 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : aux_sym_317 e (aux_decl_33 g e j) w ∈ (aux_sym_140 g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (aux_iff_lem_857 _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [sum_eq_of_matrix_lem_12, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [aux_sym_317, h]

theorem mem_of_poly_matrix_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    aux_sym_317 e (polyMatrixDef_9 g 0 ^ i * f) w ∈ (aux_sym_140 g A e).1 := by
  obtain ⟨c, rfl⟩ := sum_eq_of_poly_matrix_lem hg hf
  rw [Finset.mul_sum, sum_eq_of_poly_finset_lem_4]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : polyMatrixDef_9 g 0 ^ i * aux_decl_33 g (e - i) j = aux_decl_33 g e (i + j) := by
    rw [aux_decl_33, aux_decl_33, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, aux_lem_428, this]
  exact Submodule.smul_mem _ _ (mem_of_matrix_lem_17 g A (by omega) (hw _ (by omega)))

theorem le_of_poly_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → aux_sym_317 e' (T (aux_decl_33 g e i)) w ∈ B.1) :
    (aux_sym_140 g A e).map (polyMatrixLinearMapDef T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [sum_eq_of_matrix_lem_12, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [eq_of_poly_linear_map_lem_4 T e' (lt_of_matrix_lem_6 g i.2)]
  exact h i i.2 _ ((aux_iff_lem_857 _ _).1 hx i)

theorem le_of_poly_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (aux_decl_33 g e i) = polyMatrixDef_9 g' 0 ^ σ i * f) :
    (aux_sym_140 g A e).map (polyMatrixLinearMapDef T e e') ≤ aux_sym_140 g' A' e' := by
  refine le_of_poly_matrix_lem g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact mem_of_poly_matrix_lem hg' A' (fun r hr => hA i r hr hw) hf

theorem aux_le_lem_1308 {a : AuxStruct302 M} (h : a.AuxNs387) {e e' : ℕ} (he : e ≤ e') : (a e).map (polyMatrixCoeffDef_3 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [linear_map_eq_of_poly_lem, LinearMap.mulLeft_one, poly_linear_map_eq_lem, AuxStruct26.Sub.aux_lem_78]
  | succ n hn ih =>
    have := (AuxStruct26.Sub.aux_lem_91 _ ih).trans (h 0 1 n)
    rw [aux_sym_1805, eq_of_poly_lem_9 _ _ _ (by simpa using hn)] at this
    simpa using this

theorem aux_le_lem_8900 {a : AuxStruct302 M} (h : a.AuxNs387) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (polyMatrixCoeffDef_3 (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using aux_le_lem_1308 h he
  | succ i ih =>
    have := (AuxStruct26.Sub.aux_lem_91 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [aux_sym_1805, eq_of_poly_lem_9 _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem le_of_poly_lem_45 {a : AuxStruct302 M} (h : a.AuxNs387) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (polyMatrixCoeffDef_3 u e e') ≤ a e' := by
  have : polyMatrixCoeffDef_3 u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • polyMatrixCoeffDef_3 (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [polyMatrixCoeffDef_3, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, polyMatrixCoeffDef_3, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, sum_eq_of_finset_lem_37]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [aux_eq_lem_12521]
  exact Submodule.smul_mem _ _ (aux_le_lem_8900 h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end AuxNs231
end aux_sym_10033
end aux_sym_4249
