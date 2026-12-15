import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.MatrixLinear.PointBoundsMatrixMatrix2
import Proofs.MatrixLinear.PointBoundsMatrixLinear1894

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem SchemesCurvesNs170 : IsMatrixLinearEqPred1636 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.polynomial_rings_mem_of_has_deriv_deriv_lem
  choose T h_ideal_mem_hyp_60 hTcard using fun i =>
    (S.abs_prop_lem_68 hC.val_fld_5518 i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.CoreArithmeticNs3758) ∉ S.convexMeasureDef_14 := fun i P hP => h_ideal_mem_hyp_60 i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.CoreArithmeticNs3758 := Finset.univ.sigma T with h_step_hyp_21066
  choose y hy using hM.core_arithmetic_le_of_exp_norm_lem
  have mvpoly_poly_submodule_exists_lem_6 : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.convexMeasureDef_14 := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.core_arithmetic_iff_lem_156.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← mvpoly_poly_submodule_exists_lem_6 β hβ, ← mvpoly_poly_submodule_exists_lem_6 β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [mvpoly_poly_submodule_exists_lem_6 β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [mvpoly_poly_submodule_exists_lem_6 β hβ, mvpoly_poly_submodule_exists_lem_6 β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).suppSumProdDef 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      PointBounds.matrix_linear_prop_lem_1894 hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).val_eq_of_prime_spectrum_ideal_lem hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ PointBounds.matrixMatrixDef_2 b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((PointBounds.matrix_linear_le_of_card_lem_8 hK hB hg X b hM T hT hcard y mvpoly_poly_submodule_exists_lem_6 q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, PointBounds.matrixMatrixDef_2] using this
    obtain ⟨c, hc1, norm_le_lem_26⟩ := PointBounds.extend_2 b.1 (hK.val_fld_1726.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [norm_le_lem_26 q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := mvpoly_poly_submodule_exists_lem_6 β.1 β.2
      simp [ev, h]

end Arithmetic2.Parshin.ArtinGaloisNs2
