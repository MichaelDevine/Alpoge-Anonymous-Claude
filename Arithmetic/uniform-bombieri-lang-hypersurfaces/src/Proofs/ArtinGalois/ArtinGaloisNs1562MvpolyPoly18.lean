import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.MatrixLinear.ArtinGaloisNs1562MatrixLinearMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1562
open IntermediateField GT Set

lemma mvpolyPolyDef_18 (hS : IsMatrixLinearEqPred912) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : GeneralType F W)
    (hg : adjoin F' (range β) = ⊤) : GeneralType F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (matrix_linear_prop_lem_232 j hg hW.1) (matrix_linear_eq_lem_10552 _ hg)

theorem galois_mem_lem_4 (hT : UniformBounds.MatrixLinearStruct144) (hC : UniformBounds.IsMatrixLinearEqPred1446) (hS : UniformBounds.IsMatrixLinearEqPred912) (hD : UniformBounds.MatrixLinearNs2428) : UniformBounds.CoreArithmeticNs4000 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := matrix_linear_prop_of_matrix_lem j hF.1 (fun s => he F L j s hF) hf W
  have h3 : GeneralType F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := matrix_linear_eq_lem_6024 (α i) W
    exact mvpolyPolyDef_18 hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := matrix_linear_eq_of_lin_indep_lem_6 j hl C
  exact ⟨C, hD k F _ C j' (matrix_linear_eq_lem_7468 C (hf C)) h4 h3, h2⟩

end UniformBounds.ArtinGaloisNs1562
