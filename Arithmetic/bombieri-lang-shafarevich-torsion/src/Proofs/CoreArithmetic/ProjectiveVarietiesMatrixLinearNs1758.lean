import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisNs1964MvpolyPolySupp

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties

theorem MatrixLinearNs1758 : CoreArithmeticNs14 → CoreArithmeticStruct16 → ComplexAnalyticNs2 := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := ArtinGaloisNs1964.matrix_linear_exists_of_poly_lem k L M s hM
  choose D' hD' using fun i => ((o.val_fld_4424 k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, hle⟩ := u.artin_galois_mem_lem_1100 k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), core_arithmetic_eq_lem_15176, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D v) := by
    rw [MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact ArtinGaloisNs1964.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end ProjectiveVarieties
