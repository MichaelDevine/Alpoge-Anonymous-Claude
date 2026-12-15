module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

open Classical in
def matrixDef_76 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem core_arithmetic_eq_lem_510 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixDef_76 R f).map φ = matrixDef_76 S f := by
  ext k i; simp only [matrixDef_76, Matrix.map_apply]; split_ifs <;> simp
theorem core_arithmetic_eq_of_matrix_lem_92 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    matrixDef_76 R f * t = t.submatrix f id := by
  classical
  ext k m; simp [matrixDef_76, Matrix.mul_apply]
theorem core_arithmetic_eq_of_inj_lem_82 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : matrixDef_76 R f * (matrixDef_76 R f).transpose = 1 := by
  ext k m; simp [core_arithmetic_eq_of_matrix_lem_92, matrixDef_76, Matrix.one_apply, hf.eq_iff]
theorem core_arithmetic_eq_of_sum_lem_16 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (matrixDef_76 R fun i : ι => (i, j)).transpose * matrixDef_76 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_76, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem core_arithmetic_eq_of_sum_lem (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixDef_76 R fun _ : Unit => j).transpose * matrixDef_76 R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_76, Matrix.one_apply, @eq_comm _ i']

section ConvexMeasureNs1594
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem core_arithmetic_iff_lem_188 (f : κ → ι) (x : ι → W) : arithmeticAction W (matrixDef_76 R f) x = fun k => x (f k) := by
  classical
  funext k; simp [matrix_sum_iff_lem_12, matrixDef_76]
end ConvexMeasureNs1594

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_iff_lem_1006 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, matrix_linear_iff_lem_16, ih]

theorem matrix_le_lem_4 (t : Matrix κ ι R) (B : M.Sub κ) : (B.tensorLiouvilleDef_10 t).map t ≤ B := submodule_matrix_iff_lem_4.2 le_rfl
theorem matrix_le_lem_10 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).tensorLiouvilleDef_10 t := submodule_matrix_iff_lem_4.1 le_rfl
theorem matrix_le_lem (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (matrix_le_lem_6 t inf_le_left) (matrix_le_lem_6 t inf_le_right)
theorem core_arithmetic_le_lem_4274 (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [convex_measure_eq_lem_5700, map_smul]⟩
theorem core_arithmetic_eq_of_matrix_lem_10 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 <| by
    rw [← core_arithmetic_eq_lem_248 (R := R) x, ← h, core_arithmetic_eq_lem_24950, submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx), LinearMap.map_zero]
theorem core_arithmetic_eq_of_matrix_lem_8 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨arithmeticAction M.W s y, submodule_iff_lem_4 _, by rw [← core_arithmetic_eq_lem_24950, h, core_arithmetic_eq_lem_248]⟩
theorem core_arithmetic_eq_of_matrix_lem_616 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = tensorLiouvilleDef_10 (1 - t * s) ⊥ ⊓ A.tensorLiouvilleDef_10 s := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_24950, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← core_arithmetic_eq_lem_24950 s, h, core_arithmetic_eq_lem_248]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem core_arithmetic_iff_lem_32 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.tensorLiouvilleDef_10 (matrixDef_76 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]

theorem sum_le_of_matrix_lem_28 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_iff_lem_6.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [matrix_sum_iff_lem_12]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (submodule_iff_lem_6.1 hx i)
theorem core_arithmetic_eq_of_matrix_lem_14 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (sum_le_of_matrix_lem_28 t U) <| by
    rw [← matrix_eq_lem (pow κ U), ← h, ← matrix_eq_lem_46]
    exact matrix_le_lem_6 t (sum_le_of_matrix_lem_28 s U)
theorem matrix_mem_lem_262 (U : M.Sub Unit) : pow Unit U = U :=
  submodule_iff_lem_212 fun x => by rw [submodule_iff_lem_6]; exact ⟨fun h => h (), fun h _ => h⟩
theorem matrix_eq_lem_878 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.convex_measure_eq_lem_4092 A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).convex_measure_eq_lem_4092 (A'.map t') := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem matrix_eq_lem_624 {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.convex_measure_eq_lem_4092 A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_matrix_iff_lem, matrix_eq_lem_122]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem core_arithmetic_eq_lem_5466 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    coreArithmeticDef_34 A = Finset.univ.inf fun j => (A j).tensorLiouvilleDef_10 (matrixDef_76 R fun i => (i, j)) :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_6, core_arithmetic_iff_lem_1006, matrix_linear_iff_of_matrix_lem, Finset.mem_univ, forall_true_left, core_arithmetic_iff_lem_188]
theorem core_arithmetic_le_of_matrix_sum_lem [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).tensorLiouvilleDef_10 (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, arithmeticAction M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, arithmeticAction M.W (I j) (arithmeticAction M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [matrix_eq_zero_lem_84]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, matrix_eq_zero_lem_80, core_arithmetic_eq_lem_24950, ih]
  rw [← core_arithmetic_eq_lem_248 (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, core_arithmetic_iff_lem_1006.1 hx j hj, rfl⟩
theorem core_arithmetic_le_lem_6246 {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixDef_76 R fun i => (i, j)).transpose ≤ coreArithmeticDef_34 A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine matrix_linear_iff_lem_6.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [matrix_sum_iff_lem_12, matrixDef_76, h] using hx
  · simp only [matrix_sum_iff_lem_12, matrixDef_76, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem core_arithmetic_le_lem_416 (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixDef_76 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').tensorLiouvilleDef_10 (matrixDef_76 R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine core_arithmetic_iff_lem_1006.2 fun j' _ => core_arithmetic_iff_lem_32.2 ?_
  by_cases h : j' = j
  · simpa [matrix_sum_iff_lem_12, matrixDef_76, h] using hx
  · simp only [matrix_sum_iff_lem_12, matrixDef_76, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end CoreArithmeticNs170.Sub

end PlacedTensorLiouville
