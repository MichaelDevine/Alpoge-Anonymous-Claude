import Proofs.ComplexAnalytic.ProjectiveVarietiesMvpolyPolyIdeal
import Proofs.PolynomialRings.PolynomialRingsNs2004MatrixLinearExists

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial Arithmetic2 Arithmetic2.Hyperbolic

theorem polynomial_rings_eq_lem_5444 : IsTensorLiouvilleExistsPred → IsMvpolyPolyNatDegExistsPred2 → IsIdealPrimeNormExistsPred := by
  intro polynomial_rings_iff_lem_290 logSuppCoeffDef N P u y B k pr h_le_hyp_10246 artin_galois_prop_lem_1672 matrixLinearDef_1292
  obtain ⟨K, _, _, π, abs_ne_zero_lem_140, fr⟩ := PolynomialRingsNs2004.field P pr
  obtain ⟨n, ξ, h_step_hyp_10864⟩ := PolynomialRingsNs2004.MatrixLinearStruct10 fr
  obtain ⟨x, x0, x1, core_arithmetic_le_lem_5742⟩ := PolynomialRingsNs2004.convexMeasureDef_26 fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, val_iff_lem_160⟩, -⟩, hS⟩ := polynomial_rings_iff_lem_290 ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, core_arithmetic_le_lem_5742⟩⟩ h_step_hyp_10864
  choose S hS using hS
  have hd' : Δ = Z.matrix_linear_eq_lem_10600 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := PolynomialRingsNs2004.matrix_linear_prop_of_matrix_lem fr (W := Z.matrix_linear_nonempty_lem_12) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ h_step_hyp_10864.1).2 Z.matrix_linear_ne_zero_lem_192) val_iff_lem_160
    (fun z => h_le_hyp_10246 ((abs_ne_zero_lem_140 u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((abs_ne_zero_lem_140 f).2 m), b⟩) artin_galois_prop_lem_1672
    fun x m => matrixLinearDef_1292 x m.1 m.2
  obtain ⟨e, he⟩ := logSuppCoeffDef n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, matrixLinearDef_936, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => matrixLinearDef_936 ((abs_ne_zero_lem_140 g).2 m), fun z hz => H z fun f a => hz f ((abs_ne_zero_lem_140 f).1 a)⟩

end ProjectiveVarieties
