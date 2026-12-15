module
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section ConvexMeasureNs1594
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem matrix_sum_iff_lem_12 (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem core_arithmetic_eq_lem_24950 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) :=
  PlacedTensorLiouville.core_arithmetic_eq_lem_24950 s t x

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → W) : arithmeticAction W (matrixDef_274 R e) x = x ∘ e.symm := by
  funext k
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [matrixDef_274]
  · simp [matrixDef_274, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem matrix_eq_lem_1444 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction W t (x ∘ .inl)) (arithmeticAction W t' (x ∘ .inr)) := by
  rw [PlacedTensorLiouville.matrix_eq_lem_1444]; simp; rfl

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_212 ι κ)) x = x ∘ .inl := by
  funext i; simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_774 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]
  · rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single k (fun k' _ h => by simp [matrixMatrixDef_262, matrixDef_774, Ne.symm h]) (by simp)]
    simp [matrixMatrixDef_262, matrixDef_774]
end ConvexMeasureNs1594

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem polynomial_rings_iff_lem_6 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction A.M.W t x = y := Submodule.mem_map

private theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem matrix_linear_iff_lem_16 {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (combinatoricsGraphDef_24 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [polynomial_rings_iff_lem_6]
  simp only [matrix_linear_ne_lem_76]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem matrix_linear_iff_lem_132 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (matrix_linear_prop_lem_1388 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, matrix_linear_iff_of_matrix_lem, abs_lt_lem_460]

theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [core_arithmetic_eq_lem_20108, polynomial_rings_iff_lem_6]
  simp only [matrix_linear_eq_lem_9434]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem matrix_linear_iff_lem_2 [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem matrix_linear_iff_lem_502 {U : ι → A.M.Sub Unit} {y} : y ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, matrix_linear_iff_lem_2]
  refine forall_congr' fun j => ?_
  change arithmeticAction A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem matrix_linear_eq_lem_1576 (S : A.M.Sub ι) : combinatoricsGraphDef_24 (.refl ι) S = S :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_7504 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : combinatoricsGraphDef_24 f (combinatoricsGraphDef_24 e S) = combinatoricsGraphDef_24 (e.trans f) S :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_11850 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    combinatoricsGraphDef_24 (e.sumCongr f) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (combinatoricsGraphDef_24 e S) (combinatoricsGraphDef_24 f S') :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_2842 (S : A.M.Sub ι) (S' : A.M.Sub κ) : combinatoricsGraphDef_24 (.sumComm ι κ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 S' S :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]; exact and_comm

theorem matrix_linear_eq_lem_6830 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    combinatoricsGraphDef_24 (.sumAssoc ι κ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S S') S'') = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 S' S'') :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]; exact and_assoc

theorem matrix_linear_eq_lem_12832 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : combinatoricsGraphDef_24 (.emptySum ι κ) (matrix_linear_prop_lem_1388 S S') = S' := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem matrix_linear_eq_lem_11104 (U : A.M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : Unit => U) = U :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_502]; exact ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_eq_lem_8098 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim U U') = matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U') :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_132, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502, Sum.forall]; rfl

theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) :=
  submodule_matrix_sum_eq_lem fun y => by
    have hc : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t := by ext m i; simp [matrixMatrixDef_262, Matrix.mul_apply]
    simp only [IsAbsExistsPred156, polynomial_rings_iff_lem_6, hc, PlacedTensorLiouville.core_arithmetic_eq_lem_24950]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem matrix_eq_lem_2962 [DecidableEq ι] (S : A.M.Sub ι) : IsAbsExistsPred156 (1 : Matrix ι ι ℤ) S = S := by
  have hc : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [matrixMatrixDef_262, Matrix.one_apply]
  refine submodule_matrix_sum_eq_lem fun y => ?_
  rw [IsAbsExistsPred156, hc, polynomial_rings_iff_lem_6]
  simp only [PlacedTensorLiouville.core_arithmetic_eq_lem_248]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem matrix_ne_zero_lem (q : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (q • t) = (q : ℚ) • matrixMatrixDef_262 ℚ t := by
  ext k i; simp [matrixMatrixDef_262]

theorem matrix_linear_eq_of_matrix_lem_754 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (q • t) S = IsAbsExistsPred156 t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [IsAbsExistsPred156, polynomial_rings_iff_lem_6, matrix_ne_zero_lem, PlacedTensorLiouville.convex_measure_eq_lem_5700]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem matrix_linear_eq_of_matrix_lem_690 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    IsAbsExistsPred156 (t.submatrix f.symm id) S = combinatoricsGraphDef_24 f (IsAbsExistsPred156 t S) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  rw [matrix_linear_iff_lem_1054, IsAbsExistsPred156, IsAbsExistsPred156, polynomial_rings_iff_lem_6, polynomial_rings_iff_lem_6]
  have hact (x : ι → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (t.submatrix f.symm id)) x = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x ∘ f.symm :=
    funext fun k => by simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixMatrixDef_262]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem matrix_eq_lem_1736 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    IsAbsExistsPred156 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (IsAbsExistsPred156 t S) (IsAbsExistsPred156 t' S') := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  have hc : matrixMatrixDef_262 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrixMatrixDef_262 ℚ t) 0 0 (matrixMatrixDef_262 ℚ t') := by
    simp [matrixMatrixDef_262, Matrix.fromBlocks_map]
  simp only [IsAbsExistsPred156, hc, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_132, matrix_eq_lem_1444]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem matrix_linear_eq_lem_8160 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_24 (.sumSumSumComm ι κ ι' κ') (matrix_linear_prop_lem_1388 X Y)) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (core_arithmetic_eq_lem_20108 Y) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [abs_iff_lem_30, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem matrix_linear_eq_lem_8842 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (combinatoricsGraphDef_24 (.sumSumSumComm ι κ ι' κ') (matrix_linear_prop_lem_1388 X Y)) = matrix_linear_prop_lem_1388 (flat X) (flat Y) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem matrix_linear_eq_lem_10414 (S : A.M.Sub ι) (S' : A.M.Sub κ) : matrix_linear_prop_lem_1388 S S' =
    S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 κ ι) * matrixDef_274 ℚ (.sumComm ι κ)) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  rw [matrix_linear_iff_lem_132, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_24950, matrix_linear_ne_lem_76, matrix_linear_eq_lem_9434, matrix_linear_eq_lem_9434]
  rfl

theorem matrix_linear_eq_lem_10418 (φ : A.M.toCoreArithmeticNs170.Hom A.M.toCoreArithmeticNs170) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (φ.app ι S) (φ.app κ S') := by
  rw [matrix_linear_eq_lem_10414, matrix_linear_eq_lem_10414, map_inf, φ.matrix_fld_26, φ.matrix_fld_26]

theorem matrix_le_lem_216 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : 0 ≤ A.tau_2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem matrix_eq_lem_1976 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.tau_2 t ((A.act.hom g).app ι S) = A.tau_2 t S := by
  simp only [MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_96]

theorem matrix_linear_eq_of_matrix_lem_284 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau_2 (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = A.tau_2 t S := by
  simp only [MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_4]

theorem matrix_eq_lem_386 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.ConvexMeasureNs104 S)
    (h' : A.ConvexMeasureNs104 S') : A.tau_2 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.tau_2 t S + A.tau_2 t' S' := by
  have h₁ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem t h; have h₂ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem t' h'
  rw [MatrixLinearNs110.tau_2, MatrixLinearNs110.tau_2, MatrixLinearNs110.tau_2, ← (MatrixLinearNs110.log_prime_eq_of_matrix_lem h₁).tsum_add (MatrixLinearNs110.log_prime_eq_of_matrix_lem h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.matrix_eq_lem_1186,
    ENNReal.toReal_add (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ h₁) (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ h₂), mul_add]

theorem matrix_linear_le_of_matrix_lem_16 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    A.tau_2 (s * t) S ≤ A.tau_2 s (IsAbsExistsPred156 t S) + A.tau_2 t S := by
  have h₁ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem t h; have h₂ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem s (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ t) h)
  have h₃ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem (s * t) h
  have hle : A.logPrimeSumDef_10 (s * t) S ≤ A.logPrimeSumDef_10 s (IsAbsExistsPred156 t S) + A.logPrimeSumDef_10 t S := by
    rw [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.logPrimeSumDef_10, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact MatrixLinearNs110.witt_subspace_le_of_matrix_lem_42 ℓ s t S
  rw [MatrixLinearNs110.matrix_log_prime_ne_lem h₁, MatrixLinearNs110.matrix_log_prime_ne_lem h₂, MatrixLinearNs110.matrix_log_prime_ne_lem h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem matrix_eq_of_coeff_lem [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_25874⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) h_step_hyp_25874
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact core_arithmetic_eq_lem_15176 (ht (by rw [htv, Matrix.mulVec_zero]))

theorem matrix_linear_eq_of_matrix_inj_lem {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  classical
  obtain ⟨s, hst, hq⟩ := matrix_eq_of_coeff_lem ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • matrixMatrixDef_262 ℚ s) * matrixMatrixDef_262 ℚ t = 1 := by
    have h1 : matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [matrixMatrixDef_262, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have det_exists_lem_30 : (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥ : A.M.Sub ι) = ⊥ := submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_of_matrix_lem]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← PlacedTensorLiouville.core_arithmetic_eq_lem_248 (R := ℚ) x, ← hinv, PlacedTensorLiouville.core_arithmetic_eq_lem_24950, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S]
  rw [det_exists_lem_30, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

theorem log_abs_eq_of_matrix_lem {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.ConvexMeasureNs104 S) : A.tau_2 ((q : ℤ) • t) S = A.tau_2 t S + ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q := by
  have polynomial_rings_eq_lem_1442 : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem t h; have h₂ := MatrixLinearNs110.matrix_linear_ne_of_matrix_lem ((q : ℤ) • t) h
  have hpos : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [MatrixLinearNs110.matrix_log_prime_ne_lem h₁, MatrixLinearNs110.matrix_log_prime_ne_lem h₂, MatrixLinearNs110.log_abs_eq_of_matrix_lem_2 polynomial_rings_eq_lem_1442, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, matrix_linear_eq_of_matrix_inj_lem ht]
  simp

end PlacedTensorLiouville.CoreArithmeticNs3200
