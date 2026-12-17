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

namespace GaloisNumberFieldNs87

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem trace_eq_lem_53 (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * auxDef_7657 b i) := by
  have h1 : (auxDef_7657 b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := auxDef_7657 b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem sum_eq_lem_178 (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem aux_decl_4 (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (auxDef_7657 b c) * σ (b q)) i = b.repr (σ.symm (auxDef_7657 b i) * b q) c := by
  rw [trace_eq_lem_53, trace_eq_lem_53]
  have : σ (auxDef_7657 b c) * σ (b q) * auxDef_7657 b i = σ (auxDef_7657 b c * b q * σ.symm (auxDef_7657 b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end GaloisNumberFieldNs87

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem GaloisNumberFieldNs87.matrix_le_lem_16 (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (aux_decl_305 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hx
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem a hy

theorem alg_hom_le_lem_25 (S T : h.W.M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_151 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T)).map (matrixAlgHomDef h.b) ≤
      (h.e Unit S).aux_decl_828 (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixAlgHomDef_6 h.b σ) := fun σ => by
    rw [map_inf, h.alg_hom_fld_7]
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hx
  rw [AuxStruct26.Sub.aux_sym_46] at hy
  have h_step_44705 : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, AuxStruct26.Sub.aux_eq_lem_33] at this; exact this.1
  have h_step_17675 : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      aux_sym_47 _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixAlgHomDef_6 h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, AuxStruct26.Sub.aux_eq_lem_33] at this; exact AuxStruct26.Sub.aux_sym_206.1 this.2
  choose w h_step_21484 hw using h_step_17675
  rw [AuxStruct26.Sub.aux_iff_lem_1335]
  constructor
  · intro k
    have hk : (fun i => aux_sym_47 _ (matrixAlgHomDef h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, aux_sym_47 _ (aux_decl_305 h.b (σ (auxDef_7657 h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [aux_sym_9294, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [matrixAlgHomDef, aux_decl_305]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      GaloisNumberFieldNs87.matrix_le_lem_16 h S _ (AuxStruct26.Sub.aux_sym_206.2 ⟨_, h_step_44705 σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => aux_sym_47 _ (matrixAlgHomDef h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, aux_sym_47 _ (aux_decl_305 h.b (σ.symm (auxDef_7657 h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [aux_sym_9294, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixAlgHomDef_6 h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, aux_sym_9294]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, matrixAlgHomDef, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, matrixAlgHomDef_6, aux_decl_305, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [GaloisNumberFieldNs87.sum_eq_lem_178, GaloisNumberFieldNs87.aux_decl_4]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      GaloisNumberFieldNs87.matrix_le_lem_16 h T _ (AuxStruct26.Sub.aux_sym_206.2 ⟨_, h_step_21484 σ, rfl⟩)

end aux_sym_9833.Field.AuxNs1786
