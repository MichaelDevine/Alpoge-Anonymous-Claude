module

public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2ArtinGalois50Part2

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def complexAnalyticDef_134 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => artinGaloisDef_50 l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, matrix_linear_eq_lem_8292] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem matrix_linear_mem_of_submodule_lem_114 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    mvpoly_poly_eq_lem K' x ∈ complexAnalyticDef_134 K' A := fun l => by simpa [mvpoly_poly_eq_lem, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem matrix_linear_eq_of_matrix_lem_152 (t : Matrix κ ι K) (x : ι → W) :
    mvpoly_poly_eq_lem K' (arithmeticAction W t x) = arithmeticAction (K' ⊗[K] W) (t.map (algebraMap K K')) (mvpoly_poly_eq_lem K' x) := by
  funext k
  simp [mvpoly_poly_eq_lem, matrix_sum_iff_lem_12, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem matrix_linear_eq_of_matrix_lem_1224 (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => artinGaloisDef_50 l (arithmeticAction _ (t.map (algebraMap K K')) z k)) = arithmeticAction W t fun i => artinGaloisDef_50 l (z i) := by
  funext k
  simp [matrix_sum_iff_lem_12, map_sum, algebraMap_smul]

private theorem matrix_linear_mem_of_submodule_lem_102 {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, mvpoly_poly_eq_lem K' (fun i => artinGaloisDef_50 l (y i)) ∈ S) : y ∈ S := by
  refine matrix_linear_mem_of_submodule_lem_12 (Module.Basis.singleton Unit K) fun π => ?_
  convert h (sum_eq_lem_32 (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, mvpoly_poly_eq_lem, complex_analytic_eq_lem_252]

private theorem matrix_linear_iff_lem_560 {M : CoreArithmeticNs170.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.coreArithmeticDef_34 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.coreArithmeticDef_34, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure ArtinGaloisNs2940 {M : CoreArithmeticNs170.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  matrix_linear_mem_lem_42 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, complex_analytic_eq_lem_252 b π y ∈ X.1

namespace ArtinGaloisNs2940
section PP
variable {M : CoreArithmeticNs170.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem val_iff_lem (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := sum_eventually_lem_16 F K'
  exact ⟨fun hS x hx => matrix_linear_eq_lem_14074 b π hπ x ▸ h'.ret_mem _ (hS (h.matrix_linear_mem_lem_42 x hx)) π,
    fun hX y hy => matrix_linear_mem_of_submodule_lem_12 b fun π => h'.matrix_linear_mem_lem_42 _ (hX (h.ret_mem y hy π))⟩

theorem core_arithmetic_mem_lem_30 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X) : S = S' :=
  le_antisymm ((h.val_iff_lem h').2 le_rfl) ((h'.val_iff_lem h).2 le_rfl)

theorem core_arithmetic_exists_lem_10 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S X') : X = X' :=
  le_antisymm ((h.val_iff_lem h').1 le_rfl) ((h'.val_iff_lem h).1 le_rfl)

theorem IsWittSubspaceLePred2 (b : Module.Basis n K F) : ArtinGaloisNs2940 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, matrix_linear_eq_zero_lem_304],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, sum_eq_zero_lem_166]⟩

theorem convex_measure_prop_lem_8 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : ArtinGaloisNs2940 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.matrix_linear_mem_lem_42 x hx.1, h'.matrix_linear_mem_lem_42 x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem abs_eq_lem_14 (h : ArtinGaloisNs2940 b S X) (h' : ArtinGaloisNs2940 b S' X') : ArtinGaloisNs2940 b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact matrix_linear_eq_zero_lem_930 (K' := K') b a a' ▸ Submodule.add_mem_sup (h.matrix_linear_mem_lem_42 a ha) (h'.matrix_linear_mem_lem_42 a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact matrix_linear_eq_zero_lem_616 b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : ArtinGaloisNs2940 b S X) (t : Matrix κ ι F) :
    ArtinGaloisNs2940 b (S.map (arithmeticAction _ (t.map (algebraMap F K')))) (X.map (matrixMatrixDef_180 b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact matrix_linear_eq_of_matrix_lem_972 (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.matrix_linear_mem_lem_42 x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact matrix_linear_eq_of_matrix_lem_344 b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem tensorLiouvilleDef_10 (h : ArtinGaloisNs2940 b T Y) (t : Matrix κ ι F) :
    ArtinGaloisNs2940 b (T.comap (arithmeticAction _ (t.map (algebraMap F K')))) (Y.tensorLiouvilleDef_10 (matrixMatrixDef_180 b t)) :=
  ⟨fun x hx => (matrix_linear_eq_of_matrix_lem_972 (K' := K') b t x ▸ h.matrix_linear_mem_lem_42 _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (matrix_linear_eq_of_matrix_lem_344 b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem complexAnalyticDef_134 (b : Module.Basis n K F) (A : M.Sub ι) :
    ArtinGaloisNs2940 b (complexAnalyticDef_134 K' A.1) (Sub.coreArithmeticDef_34 fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (matrix_linear_iff_lem_560.1 hx m),
   fun y hy π => matrix_linear_iff_lem_560.2 fun j => hy (sum_eq_lem_32 b π j)⟩

theorem matrix_linear_eq_lem_5110 [DecidableEq ι] (h : ArtinGaloisNs2940 b S X) :
    S = (CoreArithmeticBlocksNs2.complexAnalyticDef_134 K' X.1).map (arithmeticAction _ ((matrixDef_292 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => matrix_linear_mem_of_submodule_lem_12 b fun π => matrix_linear_eq_lem_12462 (K' := K') b
    (complex_analytic_eq_lem_252 b π y) ▸ Submodule.mem_map_of_mem (matrix_linear_mem_of_submodule_lem_114 (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine matrix_linear_mem_of_submodule_lem_12 b fun π => ?_
  rw [matrix_linear_eq_of_matrix_lem_344, matrix_linear_eq_of_matrix_lem_972, matrix_sum_eq_lem_96, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, matrix_linear_eq_lem_12462]
  exact S.smul_mem _ (h.matrix_linear_mem_lem_42 _ (matrix_linear_iff_lem_560.1 ((ArtinGaloisNs2940.complexAnalyticDef_134 b X).ret_mem z hz π) l))
end PP

theorem up {M : ConvexMeasureNs826.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : ArtinGaloisNs2940 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), ArtinGaloisNs2940 c S Y ∧
      Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 Y = Fintype.card m * ConvexMeasureNs826.matrixLinearDef_900 X := by
  classical
  have hX := h.core_arithmetic_exists_lem_10 (h.matrix_linear_eq_lem_5110 ▸ (ArtinGaloisNs2940.complexAnalyticDef_134 (K' := K') b X).map (matrixDef_292 b ι))
  refine ⟨(Sub.coreArithmeticDef_34 fun _ : m => X).map (matrixMatrixDef_180 c ((matrixDef_292 b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.matrix_linear_eq_lem_5110] using
      (ArtinGaloisNs2940.complexAnalyticDef_134 (K' := K') c X).map ((matrixDef_292 b ι).map φ)
  · rw [card_prop_of_matrix_lem_2 φ b c (matrixDef_292 b ι) X, ← hX]
end ArtinGaloisNs2940

section MatrixLinearNs2072
variable {M : CoreArithmeticNs170.{u} K}

theorem submodule_eq_lem_248 (A B : M.Sub ι) : complexAnalyticDef_134 K' (A ⊓ B).1 = complexAnalyticDef_134 K' A.1 ⊓ complexAnalyticDef_134 K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem matrix_linear_eq_lem_11212 : complexAnalyticDef_134 K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem matrix_linear_eq_lem_4982 : complexAnalyticDef_134 K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => matrix_linear_mem_of_submodule_lem_102 fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, mvpoly_poly_eq_lem]

theorem matrix_linear_eq_lem_6530 (A B : M.Sub ι) : complexAnalyticDef_134 K' (A ⊔ B).1 = complexAnalyticDef_134 K' A.1 ⊔ complexAnalyticDef_134 K' B.1 := by
  refine le_antisymm (fun y hy => matrix_linear_mem_of_submodule_lem_102 fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show mvpoly_poly_eq_lem K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (matrix_linear_mem_of_submodule_lem_114 ha) (matrix_linear_mem_of_submodule_lem_114 ha')

theorem matrix_linear_eq_of_matrix_lem_50 (t : Matrix κ ι K) (A : M.Sub ι) :
    complexAnalyticDef_134 K' (A.map t).1 = (complexAnalyticDef_134 K' A.1).map (arithmeticAction _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => matrix_linear_mem_of_submodule_lem_102 fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ matrix_linear_eq_of_matrix_lem_152 (K' := K') t a ▸ Submodule.mem_map_of_mem (matrix_linear_mem_of_submodule_lem_114 ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact matrix_linear_eq_of_matrix_lem_1224 l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem matrix_linear_eq_of_matrix_lem_40 (t : Matrix κ ι K) (B : M.Sub κ) :
    complexAnalyticDef_134 K' (B.tensorLiouvilleDef_10 t).1 = (complexAnalyticDef_134 K' B.1).comap (arithmeticAction _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [matrix_linear_eq_of_matrix_lem_1224]; rfl
end MatrixLinearNs2072

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
