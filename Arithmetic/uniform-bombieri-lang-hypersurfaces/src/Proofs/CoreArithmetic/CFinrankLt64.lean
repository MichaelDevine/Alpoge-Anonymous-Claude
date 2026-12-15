import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.ArtinGaloisNs1020LinIndepEq
import Proofs.ArtinGalois.CMatrixLinearEventually
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1962.C
open UniformPoints2.C
theorem finrank_lt_lem_64 (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.C.IsPolynomialRingsEqPred820 := by
  intro n B h k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 _ μ l matrixMatrixDef_222 _ cd p artin_galois_mem_lem_526 lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, IsConvexMeasureLePred102⟩ := IsAbelianHeightsLePred24 DynamicalSetting.ArtinGaloisStruct462 matrixMatrixDef_222 fg (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top fg)
  obtain ⟨D', h_step_hyp_38630, -⟩ := (matrixLinearDef_1116 F K f2 σ z ((tb _ z).1 polynomial_rings_iff_lem_218.tb)).1
  obtain ⟨c, c0, hc⟩ := (matrix_linear_iff_lem_1256 k K fg σ z D polynomial_rings_iff_lem_218).2.2 F σ z D' h_step_hyp_38630
  have e : ∀ m g, g * c ^ m ∈ submoduleAbsDef_18 D' μ m ↔ g ∈ submoduleAbsDef_18 D μ m := fun m g => (((matrix_linear_iff_lem_1256 F K f2 σ z D' h_step_hyp_38630).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (IsConvexMeasureLePred102 O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((IsConvexMeasureLePred102 O).1 d) _ _ _)) (((matrix_linear_iff_lem_1256 k K fg σ z D polynomial_rings_iff_lem_218).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' h_step_hyp_38630 μ l f1 (fun _ => ge) cd p (artin_galois_mem_lem_526.imp fun _ t O d => t O ((IsConvexMeasureLePred102 O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end UniformPoints2.ArtinGaloisNs1962.C
