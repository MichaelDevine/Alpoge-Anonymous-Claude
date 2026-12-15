module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCard
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq276

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs1020
open CoreArithmeticNs170.Sub ConvexMeasureNs826 MatrixLinearNs254
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_eq_lem_7848 (p q : K[X]) (e e' : ℕ) : matrixCoeffDef_6 (p + q) e e' = matrixCoeffDef_6 p e e' + matrixCoeffDef_6 q e e' := by
  ext i j
  simp [matrixCoeffDef_6, add_mul]

theorem matrix_linear_le_lem_550 (c : K) (p : K[X]) (e e' : ℕ) : matrixCoeffDef_6 (C c * p) e e' = c • matrixCoeffDef_6 p e e' := by
  ext i j
  simp [matrixCoeffDef_6, mul_assoc]

theorem coeff_nat_deg_le_lem_120 (p : K × K) {d j : ℕ} (h : j ≤ d) : MatrixLinearOneNs.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [MatrixLinearOneNs.coeff_prop_of_sum_lem_16, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem matrix_linear_eq_of_nat_deg_lem_24 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    matrixDef_770 p e' * matrixCoeffDef_6 q e e' = MatrixLinearOneNs.val p m q • matrixDef_770 p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := MatrixLinearOneNs.artin_galois_mem_lem_24 p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [MatrixLinearOneNs.coeff_prop_of_sum_lem_16, coeff_nat_deg_le_lem_120 p hj] at h
  exact h

theorem matrix_det_nat_deg_exists_lem {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, MatrixLinearOneNs.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [coeff_nat_deg_le_lem_120 p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [coeff_nat_deg_le_lem_120 p le_rfl, h]⟩

theorem nat_deg_exists_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrixMatrixDef_274 g 0 * u + C c * matrixMatrixDef_274 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := MatrixLinearOneNs.matrix_deg_exists_of_det_lem hg (MatrixLinearOneNs.coeff_eq_lem_6 (n + 2) p)
  rw [MatrixLinearOneNs.sum_eq_of_matrix_lem_114] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (MatrixLinearOneNs.deg_sum_lt_of_matrix_lem g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_2 deg (MatrixLinearOneNs.deg_sum_lt_of_matrix_lem g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem matrix_linear_eq_of_matrix_det_lem_124 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    tensorLiouvilleDef_10 (matrixMatrixDef_86 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (matrixCoeffDef_6 (matrixMatrixDef_274 g 0 ^ q) m (m + q)) := by
  refine core_arithmetic_eq_of_matrix_lem_742 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (MatrixLinearOneNs.matrix_linear_eq_zero_of_det_deg_lem hg q (MatrixLinearOneNs.deg_lt_lem_30 j)) i
  · obtain ⟨f, hf, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 x
    obtain ⟨u, hu, rfl⟩ := MatrixLinearOneNs.deg_lt_of_det_lem hg hf hx
    exact ⟨_, MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ hu _⟩

section CMFieldProperties
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem matrix_linear_eq_lem_3860 (h : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (A j)) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun j _ => h j

theorem matrix_linear_eq_lem_5222 (h : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (A j)) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_mem_lem _ fun j _ => h j
end CMFieldProperties

variable {e e' e'' : ℕ}

def submodule_abs_le_of_matrix_lem (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (matrixCoeffDef_6 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem matrix_linear_le_lem (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (matrixCoeffDef_6 (X ^ i) e e') ≤ B) : submodule_abs_le_of_matrix_lem A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem coeff_nat_deg_sum_le_lem_22 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (matrixCoeffDef_6 p e e') ≤ submodule_abs_le_of_matrix_lem A e' := by
  have sum : matrixCoeffDef_6 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • matrixCoeffDef_6 (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [matrixCoeffDef_6, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, matrixCoeffDef_6, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine sum_le_of_matrix_lem _ _ fun i hi => (core_arithmetic_le_lem_4274 _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem matrix_linear_eq_zero_lem_904 (A : M.Sub (Fin e)) : submodule_abs_le_of_matrix_lem A e = A := by
  refine le_antisymm (matrix_linear_le_lem le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
  · simpa [matrix_coeff_nat_deg_lt_lem] using coeff_nat_deg_sum_le_lem_22 (A := A) (p := 1) (e' := e) (by simp)

theorem matrix_linear_le_lem_2266 (e e' : ℕ) : submodule_abs_le_of_matrix_lem (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [submodule_abs_le_of_matrix_lem]

theorem matrix_linear_le_lem_10 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : submodule_abs_le_of_matrix_lem A e' ≤ submodule_abs_le_of_matrix_lem B e' :=
  iSup_mono fun _ => matrix_le_lem_6 _ h

theorem nat_deg_le_lem_274 {a : ConvexMeasureNs1988 M} (ha : a.ConvexMeasureNs82) (he : e ≤ e') : submodule_abs_le_of_matrix_lem (a e) e' ≤ a e' :=
  matrix_linear_le_lem he fun i hi => core_arithmetic_le_of_nat_deg_lem_2 ha fun j hj => by rw [natDegree_X_pow]; omega

theorem matrix_linear_le_of_nat_deg_lem (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (submodule_abs_le_of_matrix_lem A e').map (matrixCoeffDef_6 q e' e'') ≤ submodule_abs_le_of_matrix_lem A e'' := by
  refine matrix_iff_lem_18.2 (matrix_linear_le_lem he fun i hi => matrix_iff_lem_18.1 ?_)
  rw [matrix_eq_lem_46, core_arithmetic_eq_of_nat_deg_lem_4 q (by simpa using hi)]
  exact coeff_nat_deg_sum_le_lem_22 (by have := nat_deg_le_lem_124 q i; omega)

theorem matrix_linear_exists_lem_1334 (he : e ≤ e') (matrix_linear_eq_zero_lem_1192 : e' ≤ e'') : submodule_abs_le_of_matrix_lem A e'' ≤ submodule_abs_le_of_matrix_lem (submodule_abs_le_of_matrix_lem A e') e'' := by
  refine matrix_linear_le_lem (he.trans matrix_linear_eq_zero_lem_1192) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e') (by simpa using ha), ← matrix_eq_lem_46]
  exact (matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 (by simpa using ha))).trans (coeff_nat_deg_sum_le_lem_22 (by simpa using hb))

theorem matrix_linear_eq_lem_5848 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (submodule_abs_le_of_matrix_lem A e').map (matrixDef_770 p e') = A.map (matrixDef_770 p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine matrix_iff_lem_18.2 (matrix_linear_le_lem he fun i hi => matrix_iff_lem_18.1 ?_)
    rw [matrix_eq_lem_46, matrix_linear_eq_of_nat_deg_lem_24 p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact core_arithmetic_le_lem_4274 _ _ _
  · obtain ⟨j, hj, val⟩ := matrix_det_nat_deg_exists_lem hp m
    rw [← matrix_linear_eq_of_matrix_lem_842 val.isUnit, ← matrix_linear_eq_of_nat_deg_lem_24 p (by simpa using hj) rfl, ← matrix_eq_lem_46]
    exact matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrix_linear_le_lem_1496 (j : ℕ) : submodule_abs_le_of_matrix_lem A (e + j + 1) ≤
    (submodule_abs_le_of_matrix_lem A (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine matrix_linear_le_lem (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := nat_deg_exists_of_matrix_det_lem hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, matrix_linear_eq_lem_7848, matrix_linear_le_lem_550]
  refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup ?_ (core_arithmetic_le_lem_4274 _ _ _))
  rw [← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e + j) (by omega), ← matrix_eq_lem_46, matrix_coeff_eq_lem_4]
  exact matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 (by omega))

theorem matrix_linear_le_lem_940 (n : ℕ) :
    tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) e) := by
  have hp : matrixMatrixDef_62 g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) d) = tensorLiouvilleDef_10 (matrixDef_770 (matrixMatrixDef_62 g) (d + 1)) ⊥ := fun d => by
    rw [matrix_linear_prop_lem_1500 hp, matrixMatrixDef_62, neg_neg]
  have val : MatrixLinearOneNs.val (matrixMatrixDef_62 g) n (matrixMatrixDef_274 g 1 ^ n) ≠ 0 := by
    rw [MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_194]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [matrixMatrixDef_62] at h
    linear_combination h
  rw [ker, ker, submodule_matrix_abs_lt_lem, matrix_linear_eq_of_nat_deg_lem_24 _ (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1 n) (by omega),
    matrix_linear_eq_of_matrix_lem_1384 val.isUnit]

theorem matrix_linear_le_lem_1328 {a : ConvexMeasureNs1988 M} (ha : a.ConvexMeasureNs82) (sat : CoreArithmeticNs426 a (matrixMatrixDef_274 g 1) 1) (e j : ℕ) :
    submodule_abs_le_of_matrix_lem (a e) (e + j + 1) ⊓ (a (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) ≤
      (submodule_abs_le_of_matrix_lem (a e) (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := matrix_le_lem_6 (matrixDef_328 (g 0 0) (g 0 1) (e + j)) (nat_deg_le_lem_274 ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (matrix_linear_le_lem_1496 hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [matrix_linear_eq_lem_11300 (a 0) ⊥, CoreArithmeticNs170.Sub.matrix_eq_lem_58, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1
  have convexMeasureDef_172 := MatrixLinearOneNs.matrix_nat_deg_le_lem_2 g 0
  have logDef_28 := MatrixLinearOneNs.matrix_nat_deg_le_lem_2 g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) d)).1 := by
    have := matrix_linear_le_lem_940 (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (matrix_linear_iff_of_matrix_lem.2 ⟨f₁, submodule_iff_lem_4 _, e₁⟩)
  have comm : matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * matrixDef_328 (g 0 0) (g 0 1) d =
      matrixDef_328 (g 0 0) (g 0 1) (d + 1 + j) * matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ (by have := matrix_nat_deg_le_lem_12 (g 0 0) (g 0 1); omega),
      core_arithmetic_eq_of_nat_deg_lem_4 _ (by have := deg (j + 1); omega), mul_comm]
  rw [core_arithmetic_eq_lem_6568, comm, ← core_arithmetic_eq_lem_6568] at e₁ ⊢
  have e₂ : f₁ = arithmeticAction M.W (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (submodule_iff_lem_2.1 ((CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_6244 hl _).le (matrix_linear_iff_of_matrix_lem.2 (submodule_iff_lem_2.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (matrix_linear_iff_of_matrix_lem.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := d + 1) (by omega), ← core_arithmetic_eq_lem_6568]
  exact coeff_nat_deg_sum_le_lem_22 (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end MatrixLinearNs1020
end ConvexMeasureNs2026
end PlacedTensorLiouville
