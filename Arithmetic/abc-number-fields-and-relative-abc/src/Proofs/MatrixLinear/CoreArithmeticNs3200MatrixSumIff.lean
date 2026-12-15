module

public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042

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
theorem core_arithmetic_eq_lem_24950 (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  ext m
  simp only [matrix_sum_iff_lem_12, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → W) : arithmeticAction W (matrixDef_274 R e) x = x ∘ e.symm := by
  ext k
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm k)]
  · simp [matrixDef_274]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [matrixDef_274, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem matrix_eq_lem_1444 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction W t (x ∘ .inl)) (arithmeticAction W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [matrix_sum_iff_lem_12]

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_212 ι κ)) x = x ∘ .inl := by
  ext i
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (.inl i)]
  · simp [matrixDef_212]
  · intro j _ hj
    simp [matrixDef_212, hj]
  · simp

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_774 ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [matrix_sum_iff_lem_12, matrixDef_774]
  · rw [matrix_sum_iff_lem_12, Finset.sum_eq_single k]
    · simp [matrixDef_774]
    · intro j _ hj
      simp [matrixDef_774, hj.symm]
    · simp
end ConvexMeasureNs1594

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem polynomial_rings_iff_lem_6 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction A.M.W t x = y := Submodule.mem_map

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (combinatoricsGraphDef_24 e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [polynomial_rings_iff_lem_6]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [matrix_linear_ne_lem_76]
    convert hx using 1
    ext i; simp
  · rw [matrix_linear_ne_lem_76]
    ext k; simp

theorem matrix_linear_iff_lem_132 {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (matrix_linear_prop_lem_1388 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← abs_lt_lem_460 (R := ℚ)]; rfl

theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [polynomial_rings_iff_lem_6]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [matrix_linear_eq_lem_9434, Sum.elim_comp_inl_inr]
  · rw [matrix_linear_eq_lem_9434]; rfl

omit [Fintype κ] in
theorem matrix_linear_iff_lem_2 [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem matrix_linear_iff_lem_502 {U : ι → A.M.Sub Unit} {y} : y ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, matrix_linear_iff_lem_2]
  refine forall_congr' fun j => ?_
  have : arithmeticAction A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (matrix_sum_iff_lem_12 _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem matrix_linear_eq_lem_1576 (S : A.M.Sub ι) : combinatoricsGraphDef_24 (.refl ι) S = S := submodule_matrix_sum_eq_lem fun _ => matrix_linear_iff_lem_1054

theorem matrix_linear_eq_lem_7504 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : combinatoricsGraphDef_24 f (combinatoricsGraphDef_24 e S) = combinatoricsGraphDef_24 (e.trans f) S :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_11850 (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    combinatoricsGraphDef_24 (e.sumCongr f) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (combinatoricsGraphDef_24 e S) (combinatoricsGraphDef_24 f S') :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; rfl

theorem matrix_linear_eq_lem_2842 (S : A.M.Sub ι) (S' : A.M.Sub κ) : combinatoricsGraphDef_24 (.sumComm ι κ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 S' S :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; exact and_comm

theorem matrix_linear_eq_lem_6830 (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    combinatoricsGraphDef_24 (.sumAssoc ι κ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S S') S'') = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 S' S'') :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; exact and_assoc

theorem matrix_linear_eq_lem_12832 [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : combinatoricsGraphDef_24 (.emptySum ι κ) (matrix_linear_prop_lem_1388 S S') = S' :=
  submodule_matrix_sum_eq_lem fun y => by
    simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem matrix_linear_eq_lem_11104 (U : A.M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : Unit => U) = U :=
  submodule_matrix_sum_eq_lem fun y => by rw [matrix_linear_iff_lem_502]; exact ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_eq_lem_8098 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim U U') = matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U') :=
  submodule_matrix_sum_eq_lem fun y => by simp only [matrix_linear_iff_lem_502, matrix_linear_iff_lem_132, Sum.forall]; rfl

theorem witt_subspace_eq_of_matrix_lem_54 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (s * t) S = IsAbsExistsPred156 s (IsAbsExistsPred156 t S) := by
  have h : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [polynomial_rings_iff_lem_6, h, core_arithmetic_eq_lem_24950]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem matrix_eq_lem_2962 [DecidableEq ι] (S : A.M.Sub ι) : IsAbsExistsPred156 (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [matrix_sum_iff_lem_12, Matrix.one_apply]
  exact submodule_matrix_sum_eq_lem fun y => by simp only [polynomial_rings_iff_lem_6, h, exists_eq_right]

theorem matrix_linear_eq_of_matrix_lem_754 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (q • t) S = IsAbsExistsPred156 t S := by
  have h (x : ι → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (q • t)) x = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) ((q : ℚ) • x) := by
    ext k; simp [matrix_sum_iff_lem_12, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [polynomial_rings_iff_lem_6, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem matrix_linear_eq_of_matrix_lem_690 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    IsAbsExistsPred156 (t.submatrix f.symm id) S = combinatoricsGraphDef_24 f (IsAbsExistsPred156 t S) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  rw [matrix_linear_iff_lem_1054, polynomial_rings_iff_lem_6, polynomial_rings_iff_lem_6]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem matrix_eq_lem_1736 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    IsAbsExistsPred156 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (IsAbsExistsPred156 t S) (IsAbsExistsPred156 t' S') := by
  have h : matrixMatrixDef_262 ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrixMatrixDef_262 ℚ t) 0 0 (matrixMatrixDef_262 ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_132, h, matrix_eq_lem_1444]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem matrix_linear_eq_lem_8160 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_24 (.sumSumSumComm ι κ ι' κ') (matrix_linear_prop_lem_1388 X Y)) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 X) (core_arithmetic_eq_lem_20108 Y) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [abs_iff_lem_30, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem matrix_linear_eq_lem_8842 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (combinatoricsGraphDef_24 (.sumSumSumComm ι κ ι' κ') (matrix_linear_prop_lem_1388 X Y)) = matrix_linear_prop_lem_1388 (flat X) (flat Y) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  simp only [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem matrix_linear_eq_lem_10414 (S : A.M.Sub ι) (S' : A.M.Sub κ) : matrix_linear_prop_lem_1388 S S' =
    S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 κ ι) * matrixDef_274 ℚ (.sumComm ι κ)) := by
  refine submodule_matrix_sum_eq_lem fun y => ?_
  change _ ↔ arithmeticAction A.M.W _ y ∈ S.1 ∧ arithmeticAction A.M.W _ y ∈ S'.1
  rw [core_arithmetic_eq_lem_24950, matrix_linear_ne_lem_76, matrix_linear_eq_lem_9434, matrix_linear_eq_lem_9434]
  rfl

theorem matrix_linear_eq_lem_10418 (φ : A.M.toCoreArithmeticNs170.Hom A.M.toCoreArithmeticNs170) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (φ.app ι S) (φ.app κ S') := by
  rw [matrix_linear_eq_lem_10414, matrix_linear_eq_lem_10414, map_inf, φ.matrix_fld_26, φ.matrix_fld_26]

theorem matrix_le_lem_216 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : 0 ≤ A.tau_2 t S := by
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem t h)]; exact ENNReal.toReal_nonneg

theorem matrix_eq_lem_1976 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.tau_2 t ((A.act.hom g).app ι S) = A.tau_2 t S := by
  simp only [tau_2, matrix_ne_lem_22, witt_subspace_eq_of_matrix_lem_96]

theorem matrix_linear_eq_of_matrix_lem_284 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau_2 (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = A.tau_2 t S := by
  simp only [tau_2, matrix_ne_lem_22, witt_subspace_eq_of_matrix_lem_4]

theorem matrix_eq_lem_386 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.ConvexMeasureNs104 S)
    (h' : A.ConvexMeasureNs104 S') : A.tau_2 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.tau_2 t S + A.tau_2 t' S' := by
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ (convex_measure_eq_lem_7706 h h')), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h'),
    ← ENNReal.toReal_add (matrix_linear_ne_of_matrix_lem _ h) (matrix_linear_ne_of_matrix_lem _ h')]
  simp only [logPrimeSumDef_10, matrix_eq_lem_1186, mul_add, ENNReal.tsum_add]

theorem matrix_linear_le_of_matrix_lem_16 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    A.tau_2 (s * t) S ≤ A.tau_2 s (IsAbsExistsPred156 t S) + A.tau_2 t S := by
  have h' : A.ConvexMeasureNs104 (IsAbsExistsPred156 t S) := matrix_eq_lem_2464 _ h
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h'),
    ← ENNReal.toReal_add (matrix_linear_ne_of_matrix_lem _ h') (matrix_linear_ne_of_matrix_lem _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨matrix_linear_ne_of_matrix_lem _ h', matrix_linear_ne_of_matrix_lem _ h⟩) ?_
  simp only [logPrimeSumDef_10, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact witt_subspace_le_of_matrix_lem_42 ℓ s t S

theorem matrix_linear_eq_of_matrix_inj_lem {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have diff_det_eq_of_matrix_lem_6 : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact core_arithmetic_eq_lem_15176 (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : IsAbsExistsPred156 ((t.conjTranspose * t).adjugate * t.conjTranspose) (IsAbsExistsPred156 t S) = S := by
    rw [← witt_subspace_eq_of_matrix_lem_54, Matrix.mul_assoc, Matrix.adjugate_mul, matrix_linear_eq_of_matrix_lem_754 diff_det_eq_of_matrix_lem_6, matrix_eq_lem_2962]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (IsAbsExistsPred156 t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem log_abs_eq_of_matrix_lem {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.ConvexMeasureNs104 S) : A.tau_2 ((q : ℤ) • t) S = A.tau_2 t S + ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), log_abs_eq_of_matrix_lem_2 hq', matrix_linear_eq_of_matrix_inj_lem ht,
    ENNReal.toReal_add (matrix_linear_ne_of_matrix_lem _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end PlacedTensorLiouville.CoreArithmeticNs3200
