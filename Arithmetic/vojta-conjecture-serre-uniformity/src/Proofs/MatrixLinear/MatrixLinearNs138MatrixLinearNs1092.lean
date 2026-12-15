module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure MatrixLinearNs1092 (M : CoreArithmeticNs170.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  prop_fld_1406 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  matrix_eq_fld_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.tensorLiouvilleDef_10 t) = (ψ B).comap (arithmeticAction F t)
  matrix_fld_10 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace MatrixLinearNs1092
variable {M : CoreArithmeticNs170.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : MatrixLinearNs1092 M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_le_lem_1218 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.prop_fld_1406, inf_eq_left.2 h]

theorem matrix_linear_eq_lem_11912 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.matrix_abs_lt_lem (κ := ι) ⊥, P.matrix_eq_fld_4, matrix_eq_zero_lem_194, Submodule.comap_zero]

def card_eq_lem_12 : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem submodule_iff_lem_140 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.card_eq_lem_12 := by
  rw [← Sub.matrix_linear_eq_zero_lem_454, Sub.submodule_le_lem_2,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.prop_fld_1406 P.matrix_linear_eq_lem_11912, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.matrix_eq_fld_4, Submodule.mem_comap, matrix_linear_eq_lem_7196]
  rfl

abbrev W : Type u := F ⧸ P.card_eq_lem_12

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.card_eq_lem_12.mkQ.compLeft α

theorem surj_eq_lem_36 (α : Type) : Surjective (P.q α) := fun w => by
  choose v core_arithmetic_eq_lem_15176 using fun i => P.card_eq_lem_12.mkQ_surjective (w i)
  exact ⟨v, funext core_arithmetic_eq_lem_15176⟩

theorem submodule_matrix_eq_lem_2 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [submodule_iff_lem_140, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem submodule_eq_of_matrix_lem_4 (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction F t v) = arithmeticAction P.W t (P.q ι v) := by
  funext k
  change P.card_eq_lem_12.mkQ (arithmeticAction F t v k) = _
  simp only [matrix_sum_iff_lem_12, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem submodule_iff_lem_194 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, submodule_matrix_eq_lem_2, sup_eq_left.2 (P.matrix_linear_le_lem_1218 bot_le)]

theorem submodule_iff_lem_38 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← submodule_iff_lem_194, Submodule.mem_comap]

theorem submodule_iff_lem_132 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, submodule_iff_lem_194]

theorem submodule_eq_lem_376 : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← submodule_matrix_eq_lem_2, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem submodule_eq_lem_386 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, matrix_linear_eq_lem_11912, Submodule.map_top, LinearMap.range_eq_top.2 (P.surj_eq_lem_36 ι)]

theorem matrix_linear_eq_lem_8114 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.surj_eq_lem_36 ι w
  simp only [Submodule.mem_inf, submodule_iff_lem_38, P.prop_fld_1406]

theorem matrix_linear_eq_of_matrix_lem_642 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.tensorLiouvilleDef_10 t) = (P.φ B).comap (arithmeticAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surj_eq_lem_36 ι w
  simp only [Submodule.mem_comap, ← submodule_eq_of_matrix_lem_4, submodule_iff_lem_38, P.matrix_eq_fld_4]

theorem matrix_linear_eq_of_matrix_lem_976 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrix_fld_10 t A core_arithmetic_eq_lem_15176)
    rw [← submodule_matrix_eq_lem_2, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.submodule_iff_lem_38.2 ha, by rw [map_add, hz, add_zero, submodule_eq_of_matrix_lem_4]⟩
  · rw [Submodule.map_le_iff_le_comap, ← matrix_linear_eq_of_matrix_lem_642, submodule_iff_lem_132]
    exact P.matrix_linear_le_lem_1218 (Sub.matrix_iff_lem_18.1 le_rfl)

theorem _root_.PlacedTensorLiouville.MatrixLinearNs138.matrix_eq_of_submodule_lem {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (convex_measure_eq_lem_4092 A B).map (arithmeticAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_linear_iff_of_submodule_lem_56]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem matrix_eq_lem_2514 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.convex_measure_eq_lem_4092 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (matrix_eq_of_submodule_lem A.1 B.1)
  rw [e, matrix_linear_eq_of_matrix_lem_976, Sub.matrix_linear_eq_lem_10700, matrix_linear_eq_lem_8114, matrix_linear_eq_of_matrix_lem_642, matrix_linear_eq_of_matrix_lem_642, matrix_eq_of_submodule_lem, matrix_linear_eq_lem_10712, matrix_linear_eq_lem_10712, convex_measure_eq_lem_4092]

theorem matrix_linear_eq_lem_9056 : SubmoduleStruct54 R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.submodule_eq_lem_376⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.matrix_linear_eq_lem_8114 A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.matrix_eq_lem_2514 A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.matrix_linear_eq_of_matrix_lem_976 t A⟩
  polynomial_rings_mem_lem_380 := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.tensorLiouvilleDef_10 t, P.matrix_linear_eq_of_matrix_lem_642 t B⟩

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

theorem surj_iff_lem : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem matrix_linear_iff_lem_1114 {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.submodule_iff_lem_132

end MatrixLinearNs1092
end PlacedTensorLiouville.MatrixLinearNs138
