module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCardPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart6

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
  ext r i
  simp [matrixCoeffDef_6, add_mul]

theorem matrix_linear_le_lem_550 (c : K) (p : K[X]) (e e' : ℕ) : matrixCoeffDef_6 (C c * p) e e' = c • matrixCoeffDef_6 p e e' := by
  ext r i
  simp [matrixCoeffDef_6, mul_assoc]

theorem coeff_nat_deg_le_lem_120 (p : K × K) {d j : ℕ} (h : j ≤ d) : MatrixLinearOneNs.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [MatrixLinearOneNs.coeff_prop_of_sum_lem_16,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem matrix_linear_eq_of_nat_deg_lem_24 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    matrixDef_770 p e' * matrixCoeffDef_6 q e e' = MatrixLinearOneNs.val p m q • matrixDef_770 p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := MatrixLinearOneNs.artin_galois_mem_lem_24 p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [coeff_nat_deg_le_lem_120 p (by omega : i ≤ e - 1), MatrixLinearOneNs.coeff_prop_of_sum_lem_16 p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, matrixDef_770, matrixCoeffDef_6, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem matrix_det_nat_deg_exists_lem {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, MatrixLinearOneNs.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [coeff_nat_deg_le_lem_120, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [coeff_nat_deg_le_lem_120 p (Nat.zero_le m)]; simp [h2]⟩

theorem nat_deg_exists_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = matrixMatrixDef_274 g 0 * u + C c * matrixMatrixDef_274 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := MatrixLinearOneNs.matrix_deg_exists_of_det_lem hg (MatrixLinearOneNs.coeff_eq_lem_6 (n + 2) p)
  rw [MatrixLinearOneNs.sum_eq_of_matrix_lem_114] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_2 hpd (MatrixLinearOneNs.deg_sum_lt_of_matrix_lem g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 j
    have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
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

theorem matrix_linear_eq_lem_3860 (h : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (A j)) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun j _ => h j

theorem matrix_linear_eq_lem_5222 (h : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (A j)) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_mem_lem _ fun j _ => h j
end CMFieldProperties

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem matrix_sum_le_lem (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem core_arithmetic_le_lem_4274 (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem core_arithmetic_eq_lem_104 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (core_arithmetic_le_lem_4274 c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using core_arithmetic_le_lem_4274 c⁻¹ (c • t) B)

private theorem matrix_linear_eq_of_matrix_lem_1242 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    tensorLiouvilleDef_10 (c • t) (⊥ : M.Sub κ) = tensorLiouvilleDef_10 t ⊥ := by
  ext x
  simp only [matrix_linear_iff_of_matrix_lem, convex_measure_eq_lem_5700, matrix_eq_lem_10, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem sum_le_of_matrix_lem (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (matrix_sum_le_lem _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def submodule_abs_le_of_matrix_lem (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (matrixCoeffDef_6 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem matrix_linear_le_lem (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (matrixCoeffDef_6 (X ^ i) e e') ≤ B) : submodule_abs_le_of_matrix_lem A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem coeff_nat_deg_sum_le_lem_22 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (matrixCoeffDef_6 p e e') ≤ submodule_abs_le_of_matrix_lem A e' := by
  have hmul : matrixCoeffDef_6 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • matrixCoeffDef_6 (X ^ i) e e' := by
    ext r j
    simp only [matrixCoeffDef_6, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine sum_le_of_matrix_lem _ _ _ fun i hi => (core_arithmetic_le_lem_4274 _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem matrix_linear_eq_zero_lem_904 (A : M.Sub (Fin e)) : submodule_abs_le_of_matrix_lem A e = A := by
  refine le_antisymm (matrix_linear_le_lem le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
  · simpa [matrix_coeff_nat_deg_lt_lem] using coeff_nat_deg_sum_le_lem_22 (A := A) (p := 1) (e' := e) (by simp)

theorem matrix_linear_le_lem_2266 (e e' : ℕ) : submodule_abs_le_of_matrix_lem (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _).le)

theorem matrix_linear_le_lem_10 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : submodule_abs_le_of_matrix_lem A e' ≤ submodule_abs_le_of_matrix_lem B e' :=
  iSup_mono fun _ => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h

theorem nat_deg_le_lem_274 {a : ConvexMeasureNs1988 M} (ha : a.ConvexMeasureNs82) (he : e ≤ e') : submodule_abs_le_of_matrix_lem (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact matrix_linear_le_lem he fun i hi => abs_le_lem_820 ha e d i (by omega)

theorem matrix_linear_le_of_nat_deg_lem (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (submodule_abs_le_of_matrix_lem A e').map (matrixCoeffDef_6 q e' e'') ≤ submodule_abs_le_of_matrix_lem A e'' := by
  rw [submodule_abs_le_of_matrix_lem, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_nat_deg_lem_4 q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact coeff_nat_deg_sum_le_lem_22 (by omega)

theorem matrix_linear_exists_lem_1334 (he : e ≤ e') (matrix_linear_eq_zero_lem_1192 : e' ≤ e'') : submodule_abs_le_of_matrix_lem A e'' ≤ submodule_abs_le_of_matrix_lem (submodule_abs_le_of_matrix_lem A e') e'' := by
  refine matrix_linear_le_lem (he.trans matrix_linear_eq_zero_lem_1192) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← core_arithmetic_eq_of_nat_deg_lem_4 _ h₁', ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 h₁')).trans (coeff_nat_deg_sum_le_lem_22 h₂')

theorem matrix_linear_eq_lem_5848 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (submodule_abs_le_of_matrix_lem A e').map (matrixDef_770 p e') = A.map (matrixDef_770 p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have IsPolyCoeffNatDegLePred6 : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [submodule_abs_le_of_matrix_lem, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
    refine iSup_le fun i => ?_
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_eq_of_nat_deg_lem_24 p (IsPolyCoeffNatDegLePred6 i (by omega)) rfl]
    exact core_arithmetic_le_lem_4274 _ _ _
  · obtain ⟨j, hj, coeff_ne_zero_of_val_lem⟩ := matrix_det_nat_deg_exists_lem hp d
    rw [← core_arithmetic_eq_lem_104 coeff_ne_zero_of_val_lem, ← matrix_linear_eq_of_nat_deg_lem_24 p (IsPolyCoeffNatDegLePred6 j hj) rfl, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrix_linear_le_lem_1496 (j : ℕ) : submodule_abs_le_of_matrix_lem A (e + j + 1) ≤
    (submodule_abs_le_of_matrix_lem A (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine matrix_linear_le_lem (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, h_step_hyp_38152⟩ := nat_deg_exists_of_matrix_det_lem hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [h_step_hyp_38152, matrix_linear_eq_lem_7848, matrix_linear_le_lem_550]
  refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup ?_ (core_arithmetic_le_lem_4274 _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← core_arithmetic_eq_of_nat_deg_lem_4 _ hu' (e + j + 1), ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_coeff_eq_lem_4]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (coeff_nat_deg_sum_le_lem_22 hu')

theorem matrix_linear_le_lem_940 (n : ℕ) :
    tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (matrixDef_328 (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (matrixDef_328 (g 0 0) (g 0 1) k) = tensorLiouvilleDef_10 (matrixDef_770 (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [matrix_linear_prop_lem_1500 hz]
    simp
  have core_arithmetic_eq_lem_15176 : MatrixLinearOneNs.val (-g 0 1, g 0 0) n (matrixMatrixDef_274 g 1 ^ n) = g.det ^ n := by
    rw [MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_194, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, submodule_matrix_abs_lt_lem, matrix_linear_eq_of_nat_deg_lem_24 _ (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1 n) (by omega), core_arithmetic_eq_lem_15176,
    matrix_linear_eq_of_matrix_lem_1242 (pow_ne_zero n hg)]

private theorem matrix_linear_exists_lem_1270 {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : arithmeticAction M.W (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ n) (e + 1) (k + 1)) f = arithmeticAction M.W (matrixDef_328 (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, arithmeticAction M.W (matrixDef_328 (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := matrix_linear_le_lem_940 hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem matrix_linear_le_lem_1328 {a : ConvexMeasureNs1988 M} (ha : a.ConvexMeasureNs82) (sat : CoreArithmeticNs426 a (matrixMatrixDef_274 g 1) 1) (e j : ℕ) :
    submodule_abs_le_of_matrix_lem (a e) (e + j + 1) ⊓ (a (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) ≤
      (submodule_abs_le_of_matrix_lem (a e) (e + j)).map (matrixDef_328 (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (matrix_linear_le_lem_1496 hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (nat_deg_le_lem_274 ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (arithmeticAction M.W (matrixDef_328 (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (tensorLiouvilleDef_10 (matrixDef_328 (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [matrix_linear_iff_of_matrix_lem, map_sub, h, sub_self]; exact zero_mem _
    rwa [CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_6244 hl, matrix_eq_lem_10, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := matrix_linear_exists_lem_1270 hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := matrix_nat_deg_le_lem_12 (g 0 0) (g 0 1); omega
    have h2 : (matrixMatrixDef_274 g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1 (j + 1); omega
    have h3 : (matrixMatrixDef_274 g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := MatrixLinearOneNs.matrix_nat_deg_le_lem_2 g 1; omega
    have h4 : (matrixMatrixDef_274 g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 1 j; omega
    have h_eq_hyp_8270 : matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * matrixDef_328 (g 0 0) (g 0 1) e₀ =
        matrixDef_328 (g 0 0) (g 0 1) (e₀ + 1 + j) * matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ h1, core_arithmetic_eq_of_nat_deg_lem_4 _ h2, mul_comm (matrixMatrixDef_274 g 1 ^ (j + 1))]
    have hf₁ : f₁ = arithmeticAction M.W (matrixCoeffDef_6 (matrixMatrixDef_274 g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (arithmeticAction M.W (matrixCoeffDef_6 (matrixMatrixDef_274 g 1) e₀ (e₀ + 1)) f₂) := by
      rw [core_arithmetic_eq_lem_6568, core_arithmetic_eq_of_nat_deg_lem_4 _ h3, ← pow_succ]
      exact inj (by rw [hy, core_arithmetic_eq_lem_6568, core_arithmetic_eq_lem_6568, h_eq_hyp_8270])
    rw [hf₁] at hmem ⊢
    have h_mem_hyp_2002 : arithmeticAction M.W (matrixCoeffDef_6 (matrixMatrixDef_274 g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact coeff_nat_deg_sum_le_lem_22 (A := a (e₀ + 1)) h4 ⟨_, h_mem_hyp_2002, rfl⟩
end Pair

end MatrixLinearNs1020
end ConvexMeasureNs2026
end PlacedTensorLiouville
