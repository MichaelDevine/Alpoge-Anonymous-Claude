module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.CoreArithmetic.CoreArithmeticNs3208SumMem358
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearNs254 PlacedTensorLiouville.ConvexMeasureNs2026.CoreArithmeticDirectedNs

section Helpers

variable {K : Type} [Field K]

theorem matrix_linear_ne_zero_lem_538 {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • IsConvexMeasureExistsPred2 (artin_galois_eq_lem_56 x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [artin_galois_eq_lem_56, IsConvexMeasureExistsPred2]
  · refine ⟨x, hx, ?_⟩
    simp only [artin_galois_eq_lem_56, hx, ite_false, IsConvexMeasureExistsPred2, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem coeff_eq_of_nat_deg_lem_36 {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (matrixDef_770 (IsConvexMeasureExistsPred2 s) e * det_ne_zero_of_lin_indep_lem f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, matrixDef_770, det_ne_zero_of_lin_indep_lem]
  induction s using OnePoint.rec with
  | infty =>
    simp only [IsConvexMeasureExistsPred2, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [IsConvexMeasureExistsPred2, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem matrix_linear_eq_lem_216 {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [convex_measure_eq_lem_5700, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem matrix_linear_eq_of_matrix_lem_426 {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 T (⊥ : M.Sub κ) = ⊥ := by
  have det_exists_lem_30 : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) det_exists_lem_30
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply CoreArithmeticNs170.Sub.ext
  intro x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (arithmeticAction M.W (LinearMap.toMatrix' g)) hx
    rwa [← core_arithmetic_eq_lem_24950, hL, core_arithmetic_eq_lem_248, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem mvpoly_poly_nat_deg_le_lem_52 (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * natDegDef_16 F G + (n - 1 - i) * natDegDef_16 F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem nat_deg_le_lem_106 {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ natDegDef_16 F G * (n - 1) := by
  refine (mvpoly_poly_nat_deg_le_lem_52 n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem matrix_linear_ne_zero_of_coprime_lem_2 (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem coeff_ne_zero_lem_10 (hδ : 1 ≤ natDegDef_16 F G) : (F.coeff (natDegDef_16 F G), G.coeff (natDegDef_16 F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (natDegDef_16 F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (natDegDef_16 F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : natDegDef_16 F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : natDegDef_16 F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem coeff_ne_zero_of_coprime_nat_deg_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (natDegDef_16 F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (natDegDef_16 F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      matrixDef_770 (IsConvexMeasureExistsPred2 s) e * matrixCoeffDef_6 u (natDegDef_16 F G * (n - 1) + 1) e * matrixCoeffDef_10 F G (natDegDef_16 F G) n =
        c • matrixDef_770 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) n := by
  have hS : matrixCoeffDef_10 F G (natDegDef_16 F G) n =
      det_ne_zero_of_lin_indep_lem (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (natDegDef_16 F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, core_arithmetic_eq_of_nat_deg_lem_24 u (fun i => Nat.lt_succ_of_le (nat_deg_le_lem_106 i.2)) e]
  have IsPolyCoeffNatDegLePred6 : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := nat_deg_le_lem_106 (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, matrix_linear_exists_lem_288⟩ := matrix_linear_ne_zero_lem_538 (coeff_ne_zero_lem_10 hδ)
    refine ⟨u.coeff (e - (natDegDef_16 F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : coeffDef_78 F G OnePoint.infty = artin_galois_eq_lem_56 (F.coeff (natDegDef_16 F G)) (G.coeff (natDegDef_16 F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have artin_galois_le_lem_3434 := congrArg (fun p => matrixDef_770 p n () i) matrix_linear_exists_lem_288
    simp only [combinatorics_graph_eq_lem_2438, Matrix.smul_apply, smul_eq_mul] at artin_galois_le_lem_3434
    rw [coeff_eq_of_nat_deg_lem_36 _ IsPolyCoeffNatDegLePred6, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * natDegDef_16 F G + (n - 1 - i) * natDegDef_16 F G = natDegDef_16 F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (natDegDef_16 F G * (n - 1) + 1)) + ((i : ℕ) * natDegDef_16 F G + (n - 1 - i) * natDegDef_16 F G) := by
      rw [hsum]
      omega
    have h_eq_hyp_7670 : G.natDegree ≤ natDegDef_16 F G := le_max_right _ _
    have h_diff_hyp_104 : F.natDegree ≤ natDegDef_16 F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (mvpoly_poly_nat_deg_le_lem_52 n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ h_eq_hyp_7670) (natDegree_pow_le_of_le _ h_diff_hyp_104),
      coeff_pow_of_natDegree_le h_eq_hyp_7670, coeff_pow_of_natDegree_le h_diff_hyp_104]
    have h_ne_hyp_320 : G.coeff (natDegDef_16 F G) ^ (i : ℕ) * F.coeff (natDegDef_16 F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * matrixDef_770 (IsConvexMeasureExistsPred2 (artin_galois_eq_lem_56 (F.coeff (natDegDef_16 F G)) (G.coeff (natDegDef_16 F G)))) n () i := artin_galois_le_lem_3434
    rw [h_ne_hyp_320]
    ring
  | coe a =>
    obtain ⟨w, hw, matrix_linear_exists_lem_288⟩ := matrix_linear_ne_zero_lem_538 (matrix_linear_ne_zero_of_coprime_lem_2 hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : coeffDef_78 F G (a : OnePoint K) = artin_galois_eq_lem_56 (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have artin_galois_le_lem_3434 := congrArg (fun p => matrixDef_770 p n () i) matrix_linear_exists_lem_288
    simp only [combinatorics_graph_eq_lem_2438, Matrix.smul_apply, smul_eq_mul] at artin_galois_le_lem_3434
    rw [coeff_eq_of_nat_deg_lem_36 _ IsPolyCoeffNatDegLePred6, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have h_ne_hyp_320 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * matrixDef_770 (IsConvexMeasureExistsPred2 (artin_galois_eq_lem_56 (F.eval a) (G.eval a))) n () i := artin_galois_le_lem_3434
    rw [eval_mul, eval_mul, eval_pow, eval_pow, h_ne_hyp_320]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]}

theorem matrix_linear_le_of_coprime_lem_10 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (𝔟 : MatrixLinearNs1896 M) (s : OnePoint K)
    (e : ℕ) : (IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e) ≤ 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) := by
  unfold IsNatDegLePred26
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun n => ?_
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun u => ?_
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := coeff_ne_zero_of_coprime_nat_deg_lem hFG hδ s hu
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
    exact bot_le
  · rw [matrix_linear_eq_lem_216 hc0]
    exact le_iSup (fun m => (𝔟.b m).map (matrixDef_770 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) m)) n

theorem matrix_linear_le_of_coprime_lem_2 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (𝔟 : MatrixLinearNs1896 M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (matrixDef_770 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) n) ≤
      (IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b (natDegDef_16 F G * (n - 1) + 1)).map
        (matrixDef_770 (IsConvexMeasureExistsPred2 s) (natDegDef_16 F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (natDegDef_16 F G * (n - 1) + 1) ≤ natDegDef_16 F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := coeff_ne_zero_of_coprime_nat_deg_lem hFG hδ s hu
  have h_le_hyp_10988 : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (matrixCoeffDef_10 F G (natDegDef_16 F G) n)).map (matrixCoeffDef_6 1 (natDegDef_16 F G * (n - 1) + 1)
      (natDegDef_16 F G * (n - 1) + 1)) ≤ IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b (natDegDef_16 F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hmem)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, hc, matrix_linear_eq_lem_216 h_le_hyp_10988]

theorem matrix_linear_eq_zero_of_matrix_coprime_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) {n e : ℕ} (he : natDegDef_16 F G * n ≤ e)
    (c : Fin n × Fin (natDegDef_16 F G) → K)
    (hc : Matrix.mulVec (det_ne_zero_of_lin_indep_lem (fun p : Fin n × Fin (natDegDef_16 F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have IsPolyCoeffNatDegLePred6 : ∀ p : Fin n × Fin (natDegDef_16 F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := nat_deg_le_lem_106 (F := F) (G := G) p.1.2
    have h2 : natDegDef_16 F G * (n - 1) + natDegDef_16 F G = natDegDef_16 F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∑ r : Fin (natDegDef_16 F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (natDegDef_16 F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (natDegDef_16 F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, det_ne_zero_of_lin_indep_lem] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := IsPolyCoeffNatDegLePred6 p; omega), zero_mul]
  have h := core_arithmetic_eq_zero_of_coprime_sum_lem hFG hδ (fun r i => c (i, r)) matrix_linear_eq_of_mvpoly_poly_lem_444
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem matrix_linear_le_of_coprime_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (b : ConvexMeasureNs1988 M) {n e : ℕ}
    (he : natDegDef_16 F G * n ≤ e) : (natDegDef_16 F G : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (b n) ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsNatDegLePred26 F G (natDegDef_16 F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [card_sum_eq_zero_lem_2, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := det_ne_zero_of_lin_indep_lem (fun p : Fin n × Fin (natDegDef_16 F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (natDegDef_16 F G), matrixCoeffDef_6 (X ^ (r : ℕ)) (natDegDef_16 F G * (n - 1) + 1) e * matrixCoeffDef_10 F G (natDegDef_16 F G) n =
      det_ne_zero_of_lin_indep_lem (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    core_arithmetic_eq_of_nat_deg_lem_24 _ (fun i => Nat.lt_succ_of_le (nat_deg_le_lem_106 i.2)) e
  have hle : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (natDegDef_16 F G) => b n).map T ≤ IsNatDegLePred26 F G (natDegDef_16 F G) b e := by
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    have hx' := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx
    have hsplit : arithmeticAction M.W T x = ∑ r : Fin (natDegDef_16 F G),
        arithmeticAction M.W (matrixCoeffDef_6 (X ^ (r : ℕ)) (natDegDef_16 F G * (n - 1) + 1) e * matrixCoeffDef_10 F G (natDegDef_16 F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, matrix_sum_iff_lem_12, Finset.sum_apply, det_ne_zero_of_lin_indep_lem, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have IsPolyCoeffNatDegLePred6 : (X ^ (r : ℕ) : K[X]).natDegree + (natDegDef_16 F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : natDegDef_16 F G * (n - 1) + natDegDef_16 F G = natDegDef_16 F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (matrixCoeffDef_10 F G (natDegDef_16 F G) n)).map (matrixCoeffDef_6 (X ^ (r : ℕ)) (natDegDef_16 F G * (n - 1) + 1) e) ≤
        IsNatDegLePred26 F G (natDegDef_16 F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le IsPolyCoeffNatDegLePred6 le_rfl))
    refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hsub ?_
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx' r, rfl⟩
  have det_exists_lem_30 : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    matrix_linear_eq_of_matrix_lem_426 fun c hc => matrix_linear_eq_zero_of_matrix_coprime_lem hFG hδ he c hc
  have hlg := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 T (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (natDegDef_16 F G) => b n)
  rw [det_exists_lem_30, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero, ConvexMeasureNs826.card_sum_eq_lem_26] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]} {𝔟 : MatrixLinearNs1896 M}

theorem matrix_linear_le_of_coprime_lem_12 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) :
    (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).ConvexMeasureNs128 ∧ (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧
      ∀ e, IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b e ≤ (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).b e := by
  have h_le_hyp_6704 : 0 ≤ 𝔟.artinGaloisDef_56 := by
    rw [← 𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have matrix_linear_eq_lem_5466 : ∀ n : ℕ, (n : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b n) ≤ 𝔟.matrix_linear_le_lem_12 := fun n => le_ciSup h_eq_hyp_258 n
  have prop_fld_1244 : (0 : ℝ) ≤ natDegDef_16 F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := MatrixLinearNs1896.coeff_tot_deg_le_of_mvpoly_poly_lem_32 (nat_deg_le_lem_220 F G (natDegDef_16 F G) 𝔟.b) 𝔟.artinGaloisDef_56
    (natDegDef_16 F G * (𝔟.matrix_linear_le_lem_12 + 𝔟.artinGaloisDef_56))
    (fun s e => (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (matrix_linear_le_of_coprime_lem_10 hFG hδ 𝔟 s e)).trans
      (𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 _)).le)
    (fun e => by
      have hq := matrix_linear_le_of_coprime_lem hFG hδ 𝔟.b (Nat.mul_div_le e (natDegDef_16 F G))
      have hd := matrix_linear_eq_lem_5466 (e / natDegDef_16 F G)
      have hlt : (e : ℝ) < natDegDef_16 F G * ((e / natDegDef_16 F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd prop_fld_1244, mul_le_mul_of_nonneg_right hlt.le h_le_hyp_6704])
  exact ⟨h1, h2, h4⟩

theorem matrix_linear_prop_of_coprime_lem_4 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) :
    (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).ConvexMeasureNs128 :=
  (matrix_linear_le_of_coprime_lem_12 hFG hδ h_eq_hyp_258).1

theorem matrix_linear_eq_of_coprime_lem_6 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) :
    (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 :=
  (matrix_linear_le_of_coprime_lem_12 hFG hδ h_eq_hyp_258).2.1

theorem matrix_linear_eq_of_coprime_lem_4 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) (s : OnePoint K) :
    (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) = 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) := by
  obtain ⟨-, hrk, hle⟩ := matrix_linear_le_of_coprime_lem_12 hFG hδ h_eq_hyp_258
  have IsSumExistsPred28 : 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s)) ≤ (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
    refine iSup_le fun n => (matrix_linear_le_of_coprime_lem_2 hFG hδ 𝔟 s n).trans
      ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).b e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) _
  have heq : ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) = ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (coeffDef_78 F G s))) := by
    rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 _), MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 _), hrk]
  by_contra coeff_ne_zero_of_val_lem
  exact (ConvexMeasureNs826.tendsto_mono_exists_lem_2 (lt_of_le_of_ne IsSumExistsPred28 (Ne.symm coeff_ne_zero_of_val_lem))).ne heq.symm

theorem matrix_linear_le_of_coprime_lem_8 (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) :
    (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).matrix_linear_le_lem_12 ≤ natDegDef_16 F G * 𝔟.matrix_linear_le_lem_12 := by
  obtain ⟨-, hrk, hle⟩ := matrix_linear_le_of_coprime_lem_12 hFG hδ h_eq_hyp_258
  have prop_fld_1244 : (0 : ℝ) ≤ natDegDef_16 F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_eq_of_mono_lem_38 (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 (IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b (natDegDef_16 F G * e)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).b (natDegDef_16 F G * e)) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (hle _)
  have h2 := matrix_linear_le_of_coprime_lem hFG hδ 𝔟.b (le_refl (natDegDef_16 F G * e))
  have h3 : (e : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ 𝔟.matrix_linear_le_lem_12 := le_ciSup h_eq_hyp_258 e
  have h4 := mul_le_mul_of_nonneg_left h3 prop_fld_1244
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end ArtinDedekindLSeries.MatrixLinearNs760
