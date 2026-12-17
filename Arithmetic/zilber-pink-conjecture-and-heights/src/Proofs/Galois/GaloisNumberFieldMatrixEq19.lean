module
public import Proofs.Galois.GaloisNumberFieldMatrix8
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29
public import Proofs.Matrix.MatrixSubmoduleEnnrealIff4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace aux_sym_9833.Field.AuxNs1786
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace GaloisNumberFieldNs76

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem matrix_sum_eq_lem_19 (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    aux_sym_47 W (aux_decl_305 b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [aux_sym_9294, Fintype.sum_prod_type]
  simp [aux_decl_305]

theorem sum_eq_of_alg_hom_lem_4 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    aux_sym_47 W (aux_sym_153 b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [aux_sym_9294, Fintype.sum_prod_type]
  simp [aux_sym_153, Fintype.sum_prod_type]

theorem sum_eq_of_alg_hom_lem (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrix_sum_of_alg_hom_lem (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => aux_sym_47 W (aux_sym_153 b) x (r, σ)) =
      ∑ c : D, aux_sym_47 W (aux_decl_305 b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [sum_eq_of_alg_hom_lem_4, Finset.sum_apply]
  simp only [matrix_sum_eq_lem_19]
  exact Finset.sum_comm

theorem matrix_sum_of_alg_hom_lem_2 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => aux_sym_47 W (aux_sym_153 b) x (r, σ)) =
      aux_sym_47 W ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixAlgHomDef_6 b σ)
        (∑ i : D, aux_sym_47 W (aux_decl_305 b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [sum_eq_of_alg_hom_lem_4, aux_sym_9294, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, matrix_sum_eq_lem_19,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, matrixAlgHomDef_6, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, sum_eq_of_alg_hom_lem, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end GaloisNumberFieldNs76

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace GaloisNumberFieldNs76

theorem matrix_le_lem_46 (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro v aux_sym_6589
  obtain ⟨u, hu, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 aux_sym_6589
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem a hu

theorem matrix_mem_lem_6 (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    aux_sym_47 _ (aux_decl_305 h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (aux_decl_305 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (matrix_le_lem_46 h S a)
  exact AuxStruct26.Sub.aux_iff_lem_16.1 hle (AuxStruct26.Sub.aux_sym_206.2 ⟨z, hz, rfl⟩)

end GaloisNumberFieldNs76

theorem alg_hom_le_lem_16 (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).aux_decl_828 (h.e Unit T)).map (aux_sym_153 h.b) ≤
      AuxStruct26.Sub.aux_decl_151 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  obtain ⟨hcol, aux_sym_10077⟩ := AuxStruct26.Sub.aux_iff_lem_1335.1 hx
  refine AuxStruct26.Sub.aux_sym_46.2 fun σ => ?_
  rw [map_inf, AuxStruct26.Sub.aux_eq_lem_33, h.alg_hom_fld_7]
  refine ⟨?_, ?_⟩
  · rw [GaloisNumberFieldNs76.matrix_sum_of_alg_hom_lem]
    exact Submodule.sum_mem _ fun c _ => GaloisNumberFieldNs76.matrix_mem_lem_6 h S _ (hcol ((), c))
  · rw [GaloisNumberFieldNs76.matrix_sum_of_alg_hom_lem_2]
    exact AuxStruct26.Sub.aux_sym_206.2
      ⟨_, Submodule.sum_mem _ fun i _ => GaloisNumberFieldNs76.matrix_mem_lem_6 h T _ (aux_sym_10077 ((), i)), rfl⟩

end aux_sym_9833.Field.AuxNs1786
