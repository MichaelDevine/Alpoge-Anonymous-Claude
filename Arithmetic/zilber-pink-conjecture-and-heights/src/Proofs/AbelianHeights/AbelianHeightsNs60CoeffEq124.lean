import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs60

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coeff_eq_lem_124 (L : PeriodPair) (c : ℂ) :
    (AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem matrix_linear_eq_lem_4464 (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L' (σ c) = (AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (coeff_eq_lem_124 L c).1, (coeff_eq_lem_124 L c).2, (coeff_eq_lem_124 L' (σ c)).1,
    (coeff_eq_lem_124 L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem abelian_heights_eq_lem_1262 (l : ℂ) (L L' : PeriodPair) (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (w : ℂ)
    (hL' : IsArtinGaloisIffPred74 L L' w) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624 L L' (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) = AddSubgroup.zmultiples (artinGaloisDef_824 L l w) := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L hc
  have hk : ∀ k : ℤ, artinGaloisDef_824 L l ((k : ℂ) * w) = k • artinGaloisDef_824 L l w := by
    intro k
    have := map_zsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L matrix_linear_le_lem_250) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelian_heights_eq_lem_128 l L L' matrix_linear_le_lem_250]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • artinGaloisDef_824 L l w = AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) z
    rw [e, matrix_linear_le_lem_250, (det_exists_lem_30 _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem abelian_heights_prop_lem_710 (l : ℂ) (L : PeriodPair) (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (artinGaloisDef_824 L l w) := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L matrix_linear_le_lem_250) N w
  rw [nsmul_eq_mul] at this
  change N • AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) w = 0
  rw [← (det_exists_lem_30 _).2 hw]
  exact this.symm

theorem abelian_heights_le_lem_462 : PolynomialRingsNs360.G.IsArtinGaloisLtPred92 := by
  intro σ l L CoreArithmeticNs428 hc hs w N hN hw L' hL' w'' hw'' L'' h_step_hyp_24320
  have h_mem_hyp_3192 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_le_hyp_1048 : CoreArithmeticNs428.lattice ≤ L''.lattice := fun z hz => (h_step_hyp_24320 z).2 ⟨0, by simpa using hz⟩
  have h1 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2130 l L L' hc h_mem_hyp_3192
  have h2 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2130 (σ l) CoreArithmeticNs428 L'' hs h_le_hyp_1048
  rw [abelian_heights_eq_lem_1262 l L L' hc w hL'] at h1
  rw [abelian_heights_eq_lem_1262 (σ l) CoreArithmeticNs428 L'' hs w'' h_step_hyp_24320, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (artinGaloisDef_824 L l w)) :=
    (abelian_heights_prop_lem_710 l L hc w N hN hw).finite_zmultiples
  have core_arithmetic_eq_lem_15176 := (AbelianHeightsNs446.F.artin_galois_eq_lem_10422 ℂ ℂ σ l (artinGaloisDef_778 σ l) (artin_galois_eq_lem_10084 σ l)
    (AddSubgroup.zmultiples (artinGaloisDef_824 L l w))).2.2.2.2
  have ha : AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l) = σ (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) := by simp [AbelianHeightsNs446.polynomial_rings_le_lem_2]
  refine matrix_linear_eq_lem_4464 σ L' L'' (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) ?_
  rw [← ha, h2, h1]
  convert core_arithmetic_eq_lem_15176 using 2

end

end PolynomialRingsNs360.G.AbelianHeightsNs60

namespace PolynomialRingsNs360.G

theorem matrix_linear_eq_lem_2762 : IsArtinGaloisLtPred92 := AbelianHeightsNs60.abelian_heights_le_lem_462

end PolynomialRingsNs360.G
