module
public import Proofs.ArtinGalois.ArtinGaloisNs730Ideal168
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace AnalyticZeroFree.Field.ArtinGaloisNs730
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs2162

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem matrix_linear_eq_of_finrank_lem_12 (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * idealDef_168 b i) := by
  have h1 : (idealDef_168 b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := idealDef_168 b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem sum_eq_lem_546 (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem mvpoly_poly_tot_deg_exists_lem (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (idealDef_168 b c) * σ (b q)) i = b.repr (σ.symm (idealDef_168 b i) * b q) c := by
  rw [matrix_linear_eq_of_finrank_lem_12, matrix_linear_eq_of_finrank_lem_12]
  have : σ (idealDef_168 b c) * σ (b q) * idealDef_168 b i = σ (idealDef_168 b c * b q * σ.symm (idealDef_168 b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end ArtinGaloisNs2162

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem ArtinGaloisNs2162.matrix_le_lem_76 (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (matrixDef_8 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hx
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact S.1.smul_mem a hy

theorem artin_galois_le_lem_1794 (S T : h.W.M.Sub Unit) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T)).map (matrixDef_114 h.b) ≤
      (h.e Unit S).convexMeasureDef_624 (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixDef_662 h.b σ) := fun σ => by
    rw [map_inf, h.prop_fld_336]
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hy
  have h_step_hyp_50516 : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22] at this; exact this.1
  have h_eq_hyp_3080 : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      arithmeticAction _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixDef_662 h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22] at this; exact CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 this.2
  choose w h_step_hyp_24250 hw using h_eq_hyp_3080
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_832]
  constructor
  · intro k
    have hk : (fun i => arithmeticAction _ (matrixDef_114 h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction _ (matrixDef_8 h.b (σ (idealDef_168 h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [matrix_sum_iff_lem_12, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [matrixDef_114, matrixDef_8]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      ArtinGaloisNs2162.matrix_le_lem_76 h S _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, h_step_hyp_50516 σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => arithmeticAction _ (matrixDef_114 h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction _ (matrixDef_8 h.b (σ.symm (idealDef_168 h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [matrix_sum_iff_lem_12, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixDef_662 h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, matrix_sum_iff_lem_12]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, matrixDef_114, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, matrixDef_662, matrixDef_8, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [ArtinGaloisNs2162.sum_eq_lem_546, ArtinGaloisNs2162.mvpoly_poly_tot_deg_exists_lem]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      ArtinGaloisNs2162.matrix_le_lem_76 h T _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, h_step_hyp_24250 σ, rfl⟩)

end AnalyticZeroFree.Field.ArtinGaloisNs730
