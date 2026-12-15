module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function
universe u

variable {R : Type} [CommRing R]

structure MatrixLinearNs1092 (M : CoreArithmeticNs170.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  prop_fld_1406 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  matrix_eq_fld_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.tensorLiouvilleDef_10 t) = (ψ B).comap (arithmeticAction F t)
  matrix_fld_10 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace MatrixLinearNs1092
variable {M : CoreArithmeticNs170.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : MatrixLinearNs1092 M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_le_lem_1218 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← prop_fld_1406, inf_eq_left.mpr h])

theorem matrix_linear_eq_lem_11912 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.matrix_abs_lt_lem (⊥ : M.Sub Unit), matrix_eq_fld_4, matrix_eq_zero_lem_194, Submodule.comap_zero]

private theorem matrix_linear_eq_lem_8558 {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.prop_fld_1406⟩, P.matrix_linear_eq_lem_11912⟩ : InfTopHom (M.Sub ι) _) s A

def card_eq_lem_12 : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem submodule_iff_lem_140 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.card_eq_lem_12 := by
  rw [← Sub.matrix_linear_eq_zero_lem_454 (ι := ι), Sub.submodule_le_lem_2, matrix_linear_eq_lem_8558]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, matrix_eq_fld_4,
    Submodule.mem_comap, matrix_linear_eq_lem_7196]
  rfl

abbrev W : Type u := F ⧸ P.card_eq_lem_12

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.card_eq_lem_12.mkQ.compLeft α

theorem surj_eq_lem_36 (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.card_eq_lem_12).comp_left

theorem submodule_matrix_eq_lem_2 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, submodule_iff_lem_140, funext_iff]

theorem submodule_eq_of_matrix_lem_4 (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction F t v) = arithmeticAction P.W t (P.q ι v) := by
  funext k
  simp [q, matrix_sum_iff_lem_12, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem submodule_iff_lem_194 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, submodule_matrix_eq_lem_2, sup_eq_left.mpr (P.matrix_linear_le_lem_1218 bot_le)]

theorem submodule_iff_lem_38 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, submodule_iff_lem_194]

theorem submodule_iff_lem_132 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [submodule_iff_lem_194] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem submodule_eq_lem_376 : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.submodule_matrix_eq_lem_2.ge)

theorem submodule_eq_lem_386 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, matrix_linear_eq_lem_11912, Submodule.map_top, LinearMap.range_eq_top.mpr (P.surj_eq_lem_36 ι)]

theorem matrix_linear_eq_lem_8114 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.surj_eq_lem_36 ι) (by simp [submodule_iff_lem_194, prop_fld_1406])

theorem matrix_linear_eq_of_matrix_lem_642 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.tensorLiouvilleDef_10 t) = (P.φ B).comap (arithmeticAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surj_eq_lem_36 ι w
  simp only [Submodule.mem_comap, ← submodule_eq_of_matrix_lem_4, submodule_iff_lem_38, matrix_eq_fld_4]

theorem matrix_linear_eq_of_matrix_lem_976 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.matrix_fld_10 t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ arithmeticAction F t = arithmeticAction P.W t ∘ₗ P.q ι := LinearMap.ext (P.submodule_eq_of_matrix_lem_4 t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.submodule_eq_lem_376.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← matrix_linear_eq_of_matrix_lem_642]
    exact Submodule.map_mono (P.matrix_linear_le_lem_1218 (Sub.matrix_iff_lem_18.mp le_rfl))

theorem _root_.PlacedTensorLiouville.MatrixLinearNs138.matrix_eq_of_submodule_lem {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (convex_measure_eq_lem_4092 A B).map (arithmeticAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, matrix_linear_iff_of_submodule_lem_56, matrix_eq_lem_122, core_arithmetic_eq_lem_248]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem matrix_eq_lem_2514 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.convex_measure_eq_lem_4092 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.matrix_linear_eq_lem_200, Sub.matrix_eq_lem_12]; exact matrix_eq_of_submodule_lem A.1 B.1)
  rw [h, matrix_linear_eq_of_matrix_lem_976, Sub.matrix_linear_eq_lem_10700, matrix_linear_eq_lem_8114, matrix_linear_eq_of_matrix_lem_642, matrix_linear_eq_of_matrix_lem_642, matrix_linear_eq_lem_10712, matrix_linear_eq_lem_10712, matrix_eq_of_submodule_lem]
  rfl

theorem matrix_linear_eq_lem_9056 : SubmoduleStruct54 R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.submodule_eq_lem_376⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.matrix_linear_eq_lem_8114 A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.matrix_eq_lem_2514 A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.matrix_linear_eq_of_matrix_lem_976 t A⟩
  polynomial_rings_mem_lem_380 := fun t _ ⟨B, hB⟩ => ⟨B.tensorLiouvilleDef_10 t, hB ▸ P.matrix_linear_eq_of_matrix_lem_642 t B⟩ }

def convexMeasureDef_26 : CoreArithmeticNs170.{u} R := CoreArithmeticNs170.convexMeasureDef_16 P.W _ P.matrix_linear_eq_lem_9056

def hom : M.Hom P.convexMeasureDef_26 where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.matrix_eq_lem_2514 A B)
      map_inf' A B := Subtype.ext (P.matrix_linear_eq_lem_8114 A B)
      map_top' := Subtype.ext P.submodule_eq_lem_386
      map_bot' := Subtype.ext P.submodule_eq_lem_376 }
  core_arithmetic_eq_lem_4674 t A := Subtype.ext (P.matrix_linear_eq_of_matrix_lem_976 t A)
  matrix_fld_26 t B := Subtype.ext (P.matrix_linear_eq_of_matrix_lem_642 t B)

theorem surj_iff_lem : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem matrix_linear_iff_lem_1114 {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.submodule_iff_lem_132

end MatrixLinearNs1092
end PlacedTensorLiouville.MatrixLinearNs138
