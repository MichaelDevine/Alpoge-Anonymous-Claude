module

public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2ArtinGalois50

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def complexAnalyticDef_134 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => artinGaloisDef_50 l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, matrix_linear_eq_lem_8292] using hy _

omit [Fintype ι] in
theorem matrix_linear_mem_of_submodule_lem_114 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    mvpoly_poly_eq_lem K' x ∈ complexAnalyticDef_134 K' A := fun l => by simp only [mvpoly_poly_eq_lem, matrix_linear_eq_lem_530]; exact A.smul_mem (l 1) hx

structure ArtinGaloisNs2940 {M : CoreArithmeticNs170.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  matrix_linear_mem_lem_42 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, complex_analytic_eq_lem_252 b π y ∈ X.1

namespace ArtinGaloisNs2940
section PP
variable {M : CoreArithmeticNs170.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem val_iff_lem (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => matrix_linear_mem_of_submodule_lem_12 b fun π => h'.matrix_linear_mem_lem_42 _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := sum_eventually_lem_16 F K'
  rw [← matrix_linear_eq_lem_14074 b π hπ x]
  exact h'.ret_mem _ (l (h.matrix_linear_mem_lem_42 x hx)) π

theorem core_arithmetic_mem_lem_30 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X) : S = S' :=
  le_antisymm ((h.val_iff_lem h').2 le_rfl) ((h'.val_iff_lem h).2 le_rfl)

theorem core_arithmetic_exists_lem_10 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S X') : X = X' :=
  le_antisymm ((h.val_iff_lem h').1 le_rfl) ((h'.val_iff_lem h).1 le_rfl)

theorem IsWittSubspaceLePred2 (b : Module.Basis n K F) : ArtinGaloisNs2940 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.submodule_iff_lem_2.1 hx, matrix_linear_eq_zero_lem_304]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, sum_eq_zero_lem_166]; exact zero_mem _⟩

theorem convex_measure_prop_lem_8 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : ArtinGaloisNs2940 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.matrix_linear_mem_lem_42 x hx.1, h'.matrix_linear_mem_lem_42 x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem abs_eq_lem_14 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : ArtinGaloisNs2940 b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.submodule_matrix_iff_lem.1 hx
    rw [matrix_linear_eq_zero_lem_930]
    exact Submodule.add_mem_sup (h.matrix_linear_mem_lem_42 a ha) (h'.matrix_linear_mem_lem_42 a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [matrix_linear_eq_zero_lem_616]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : ArtinGaloisNs2940 b S X) (t : Matrix κ ι F) :
    ArtinGaloisNs2940 b (S.map (arithmeticAction _ (t.map (algebraMap F K')))) (X.map (matrixMatrixDef_180 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.matrix_linear_mem_lem_42 x hx, (matrix_linear_eq_of_matrix_lem_972 b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (matrix_linear_eq_of_matrix_lem_344 b π t y).symm⟩

theorem tensorLiouvilleDef_10 (h : ArtinGaloisNs2940 b T Y) (t : Matrix κ ι F) :
    ArtinGaloisNs2940 b (T.comap (arithmeticAction _ (t.map (algebraMap F K')))) (Y.tensorLiouvilleDef_10 (matrixMatrixDef_180 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← matrix_linear_eq_of_matrix_lem_972]; exact h.matrix_linear_mem_lem_42 _ hx,
    fun y hy π => by rw [Sub.matrix_linear_iff_of_matrix_lem, ← matrix_linear_eq_of_matrix_lem_344]; exact h.ret_mem _ hy π⟩

theorem complexAnalyticDef_134 (b : Module.Basis n K F) (A : M.Sub ι) : ArtinGaloisNs2940 b (complexAnalyticDef_134 K' A.1) (Sub.coreArithmeticDef_34 fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.matrix_linear_iff_lem_6.2 fun l => hy (sum_eq_lem_32 b π l)⟩
  rw [matrix_sum_eq_lem_96]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_lem_114 (Sub.matrix_linear_iff_lem_6.1 hx l))

theorem matrix_linear_eq_lem_5110 [DecidableEq ι] (h : ArtinGaloisNs2940 b S X) :
    S = (CoreArithmeticBlocksNs2.complexAnalyticDef_134 K' X.1).map (arithmeticAction _ ((matrixDef_292 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => matrix_linear_mem_of_submodule_lem_12 b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, matrix_linear_mem_of_submodule_lem_114 (h.ret_mem y hy π), matrix_linear_eq_lem_12462 b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => matrix_linear_mem_of_submodule_lem_12 b fun π => ?_
    rw [matrix_sum_eq_lem_96]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, matrix_linear_eq_lem_12462]
    exact h.matrix_linear_mem_lem_42 _ (hy (sum_eq_lem_32 b π l))
end PP

theorem up {M : ConvexMeasureNs826.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : ArtinGaloisNs2940 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), ArtinGaloisNs2940 c S Y ∧ Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 Y = Fintype.card m * ConvexMeasureNs826.matrixLinearDef_900 X := by
  classical
  have hX : (Sub.coreArithmeticDef_34 fun _ : n => X).map (matrixMatrixDef_180 b (matrixDef_292 b ι)) = X :=
    ((complexAnalyticDef_134 b X).map (matrixDef_292 b ι)).core_arithmetic_exists_lem_10 (by rwa [← h.matrix_linear_eq_lem_5110])
  have e : ((matrixDef_292 b ι).map φ).map (algebraMap E K') = (matrixDef_292 b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (complexAnalyticDef_134 (K' := K') c X).map ((matrixDef_292 b ι).map φ)
  rw [e, ← h.matrix_linear_eq_lem_5110] at hY
  exact ⟨_, hY, by rw [card_prop_of_matrix_lem_2 φ b c, hX]⟩
end ArtinGaloisNs2940

section MatrixLinearNs2072
variable {M : CoreArithmeticNs170.{u} K}

theorem submodule_eq_lem_248 (A B : M.Sub ι) : complexAnalyticDef_134 K' (A ⊓ B).1 = complexAnalyticDef_134 K' A.1 ⊓ complexAnalyticDef_134 K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem matrix_linear_eq_lem_11212 : complexAnalyticDef_134 K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem matrix_linear_eq_lem_4982 : complexAnalyticDef_134 K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := ArtinGaloisNs2940.complexAnalyticDef_134 (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.matrix_linear_eq_zero_lem_1442] at h
  exact h.core_arithmetic_mem_lem_30 (.IsWittSubspaceLePred2 _)

theorem matrix_linear_eq_lem_6530 (A B : M.Sub ι) : complexAnalyticDef_134 K' (A ⊔ B).1 = complexAnalyticDef_134 K' A.1 ⊔ complexAnalyticDef_134 K' B.1 := by
  have h := ArtinGaloisNs2940.complexAnalyticDef_134 (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.submodule_eq_lem_424] at h
  exact h.core_arithmetic_mem_lem_30 ((ArtinGaloisNs2940.complexAnalyticDef_134 _ A).abs_eq_lem_14 (.complexAnalyticDef_134 _ B))

theorem matrix_linear_eq_of_matrix_lem_50 (t : Matrix κ ι K) (A : M.Sub ι) :
    complexAnalyticDef_134 K' (A.map t).1 = (complexAnalyticDef_134 K' A.1).map (arithmeticAction _ (t.map (algebraMap K K'))) := by
  have h := (ArtinGaloisNs2940.complexAnalyticDef_134 (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [core_arithmetic_eq_of_matrix_lem_104, polynomial_rings_eq_lem_584] at h
  exact (ArtinGaloisNs2940.complexAnalyticDef_134 _ _).core_arithmetic_mem_lem_30 h

theorem matrix_linear_eq_of_matrix_lem_40 (t : Matrix κ ι K) (B : M.Sub κ) :
    complexAnalyticDef_134 K' (B.tensorLiouvilleDef_10 t).1 = (complexAnalyticDef_134 K' B.1).comap (arithmeticAction _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [matrix_sum_iff_lem_12]
end MatrixLinearNs2072

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
