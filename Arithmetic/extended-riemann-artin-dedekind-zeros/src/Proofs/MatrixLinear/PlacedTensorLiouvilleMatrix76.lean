module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

open Classical in
def matrixDef_76 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem core_arithmetic_eq_lem_510 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixDef_76 R f).map φ = matrixDef_76 S f := submodule_iff_lem_204 φ f
theorem core_arithmetic_eq_of_matrix_lem_92 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    matrixDef_76 R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [matrixDef_76, Matrix.mul_apply]
theorem core_arithmetic_eq_of_inj_lem_82 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : matrixDef_76 R f * (matrixDef_76 R f).transpose = 1 := by
  ext k k'
  simp [core_arithmetic_eq_of_matrix_lem_92, matrixDef_76, Matrix.one_apply, hf.eq_iff]
theorem core_arithmetic_eq_of_sum_lem_16 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (matrixDef_76 R fun i : ι => (i, j)).transpose * matrixDef_76 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_76, Matrix.one_apply, ite_and]
theorem core_arithmetic_eq_of_sum_lem (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixDef_76 R fun _ : Unit => j).transpose * matrixDef_76 R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixDef_76, Matrix.one_apply]

section ConvexMeasureNs1594
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem core_arithmetic_iff_lem_188 (f : κ → ι) (x : ι → W) : arithmeticAction W (matrixDef_76 R f) x = fun k => x (f k) :=
  matrix_linear_eq_lem_7196 f x
end ConvexMeasureNs1594

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_iff_lem_1006 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (submodule_iff_lem_4 _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, matrix_linear_iff_lem_16, ih]; simp

theorem matrix_le_lem_4 (t : Matrix κ ι R) (B : M.Sub κ) : (B.tensorLiouvilleDef_10 t).map t ≤ B :=
  (submodule_matrix_iff_lem_2 t).l_u_le B
theorem matrix_le_lem_10 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).tensorLiouvilleDef_10 t :=
  (submodule_matrix_iff_lem_2 t).le_u_l A
theorem matrix_le_lem (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (matrix_le_lem_6 t inf_le_left) (matrix_le_lem_6 t inf_le_right)
theorem core_arithmetic_le_lem_4274 (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [matrix_linear_iff_lem_580]; rintro _ ⟨x, hx, rfl⟩
  exact polynomial_rings_iff_lem_6.2 ⟨c • x, A.1.smul_mem c hx, by rw [convex_measure_eq_lem_5700, map_smul]⟩
theorem core_arithmetic_eq_of_matrix_lem_10 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    tensorLiouvilleDef_10 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (matrix_linear_iff_lem_580.2 fun x hx => ?_) bot_le
  rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2] at hx
  rw [submodule_iff_lem_2, ← core_arithmetic_eq_lem_248 (R := R) (W := M.W) x, ← h, core_arithmetic_eq_lem_24950, hx, map_zero]
theorem core_arithmetic_eq_of_matrix_lem_8 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (matrix_linear_iff_lem_580.2 fun y _ => ?_)
  exact polynomial_rings_iff_lem_6.2 ⟨arithmeticAction M.W s y, submodule_iff_lem_4 _, by rw [core_arithmetic_eq_lem_6568, h, core_arithmetic_eq_lem_248]⟩
theorem core_arithmetic_eq_of_matrix_lem_616 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = tensorLiouvilleDef_10 (1 - t * s) ⊥ ⊓ A.tensorLiouvilleDef_10 s := by
  apply submodule_iff_lem_212; intro y
  rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, polynomial_rings_iff_lem_6, matrix_eq_lem_788, core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_24950, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : arithmeticAction M.W s (arithmeticAction M.W t x) = x := by rw [core_arithmetic_eq_lem_6568, h, core_arithmetic_eq_lem_248]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem core_arithmetic_iff_lem_32 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.tensorLiouvilleDef_10 (matrixDef_76 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  matrix_linear_iff_lem_450

theorem sum_le_of_matrix_lem_28 (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [matrix_linear_iff_lem_580]; intro y hy
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  rw [submodule_iff_lem_6] at hx ⊢; intro k
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem core_arithmetic_eq_of_matrix_lem_14 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (sum_le_of_matrix_lem_28 t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [matrix_eq_lem_46, h, matrix_eq_lem]
    _ ≤ (pow ι U).map t := matrix_le_lem_6 t (sum_le_of_matrix_lem_28   s U)
theorem matrix_mem_lem_262 (U : M.Sub Unit) : pow Unit U = U :=
  submodule_iff_lem_212 fun x => by rw [submodule_iff_lem_6]; exact ⟨fun h => h (), fun h _ => h⟩
theorem matrix_eq_lem_878 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.convex_measure_eq_lem_4092 A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).convex_measure_eq_lem_4092 (A'.map t') := by
  apply submodule_iff_lem_212; intro y
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, matrix_linear_eq_lem_13958⟩, ⟨b, hb, artin_galois_le_lem_2990⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun matrix_linear_eq_lem_13958 i, congrFun artin_galois_le_lem_2990 i]⟩
theorem matrix_eq_lem_624 {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.convex_measure_eq_lem_4092 A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply submodule_iff_lem_212; intro w
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_matrix_iff_lem, matrix_eq_lem_122]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem core_arithmetic_eq_lem_5466 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    coreArithmeticDef_34 A = Finset.univ.inf fun j => (A j).tensorLiouvilleDef_10 (matrixDef_76 R fun i => (i, j)) :=
  submodule_eq_lem_2 A
theorem core_arithmetic_le_of_matrix_sum_lem [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).tensorLiouvilleDef_10 (P j)) ≤ B := by
  rw [matrix_linear_iff_lem_580]; intro x hx
  rw [core_arithmetic_iff_lem_1006] at hx
  have key : arithmeticAction M.W (∑ j, I j * P j) x = ∑ j, arithmeticAction M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => arithmeticAction M.W t x) (matrix_eq_zero_lem_80 · · x)) _ _
  rw [← core_arithmetic_eq_lem_248 (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => matrix_linear_iff_lem_580.1 (hA j) _
    (polynomial_rings_iff_lem_6.2 ⟨_, matrix_linear_iff_of_matrix_lem.1 (hx j (Finset.mem_univ j)), (core_arithmetic_eq_lem_24950 _ _ _).symm⟩)
theorem core_arithmetic_le_lem_6246 {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixDef_76 R fun i => (i, j)).transpose ≤ coreArithmeticDef_34 A := by
  rw [matrix_linear_iff_lem_580]; intro y hy
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  rw [matrix_linear_iff_lem_6]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [matrix_sum_iff_lem_12, matrixDef_76]
  · convert (A j').1.zero_mem using 1; funext i; simp [matrix_sum_iff_lem_12, matrixDef_76, hj]
theorem core_arithmetic_le_lem_416 (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixDef_76 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').tensorLiouvilleDef_10 (matrixDef_76 R fun _ => j') := by
  rw [matrix_linear_iff_lem_580]; intro y hy
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  rw [core_arithmetic_iff_lem_1006]; intro j' _
  rw [core_arithmetic_iff_lem_32]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [matrix_sum_iff_lem_12, matrixDef_76]
  · convert (U j').1.zero_mem using 1; funext u; simp [matrix_sum_iff_lem_12, matrixDef_76, hj]
end CoreArithmeticNs170.Sub

end PlacedTensorLiouville
