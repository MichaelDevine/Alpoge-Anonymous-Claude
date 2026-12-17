module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}

lemma eq_zero_of_zmod_lem (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma aux_eq_lem_3295 (P : auxDef_4766 W) : aux_sym_5431 W 1 P = P := by
  cases P <;> rfl

lemma eq_of_alg_hom_lem_104 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    aux_sym_5431 W (σ * τ) P = aux_sym_5431 W σ (aux_sym_5431 W τ P) := by
  cases P <;> rfl

lemma mem_of_alg_hom_zmod_lem (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    aux_sym_5431 W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, eq_zero_of_zmod_lem, map_zero, map_zero])

noncomputable def aux_decl_522 (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (mem_of_alg_hom_zmod_lem he σ v)).choose

lemma eq_of_alg_hom_zmod_lem_9 (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (aux_decl_522 he σ v) = aux_sym_5431 W σ (e v) :=
  (AddMonoidHom.mem_range.mp (mem_of_alg_hom_zmod_lem he σ v)).choose_spec

noncomputable def algHomZmodDef_6 (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := aux_decl_522 he σ
  map_zero' := he.1 (by simp [eq_of_alg_hom_zmod_lem_9])
  map_add' v w := he.1 (by simp [eq_of_alg_hom_zmod_lem_9])

noncomputable def matrixLinearMapAlgHomDef_3 (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((algHomZmodDef_6 he σ).toZModLinearMap p)

lemma eq_of_alg_hom_zmod_lem_8 (he : weierstrassZmodDef_3 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    aux_sym_5431 W σ (e v) = e (matrixLinearMapAlgHomDef_3 he σ *ᵥ v) := by
  rw [matrixLinearMapAlgHomDef_3, LinearMap.toMatrix'_mulVec]
  exact (eq_of_alg_hom_zmod_lem_9 he σ v).symm

lemma eq_of_matrix_alg_hom_lem (he : weierstrassZmodDef_3 W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, aux_sym_5431 W σ (e v) = e (A *ᵥ v)) : matrixLinearMapAlgHomDef_3 he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← eq_of_alg_hom_zmod_lem_8, h])

noncomputable def matrixAlgHomZmodDef (he : weierstrassZmodDef_3 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixLinearMapAlgHomDef_3 he
  map_one' := eq_of_matrix_alg_hom_lem he fun v => by rw [aux_eq_lem_3295, Matrix.one_mulVec]
  map_mul' σ τ := eq_of_matrix_alg_hom_lem he fun v => by
    rw [eq_of_alg_hom_lem_104, eq_of_alg_hom_zmod_lem_8 he τ, eq_of_alg_hom_zmod_lem_8 he σ, Matrix.mulVec_mulVec]

noncomputable def aux_sym_10531 (he : weierstrassZmodDef_3 W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (matrixAlgHomZmodDef he).toHomUnits

theorem matrix_zmod_eq_of_alg_hom_lem_2 (he : weierstrassZmodDef_3 W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    aux_sym_5431 W σ (e v) = e ((aux_sym_10531 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  eq_of_alg_hom_zmod_lem_8 he σ v

theorem eq_of_matrix_alg_hom_lem_6 (he : weierstrassZmodDef_3 W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, aux_sym_5431 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    aux_sym_10531 he σ = g :=
  Units.ext (eq_of_matrix_alg_hom_lem he h)

theorem of_zmod_lem_149 (he : weierstrassZmodDef_3 W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (aux_sym_10531 he).range) : weierstrassMatrixZmodDef_4 W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [matrix_zmod_eq_of_alg_hom_lem_2 he, hσ]; rfl⟩

end AuxNs3019.AuxNs273
