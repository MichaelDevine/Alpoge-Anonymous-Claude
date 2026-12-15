import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesNs32
import Proofs.SchemesCurves.TSchemesCurvesExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {m g : ℕ}

private def schemesCurvesDef_134 (c : WittSubspaceNs1084 A.X (Fin m)) : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem schemes_curves_eq_lem_1502 {c : WittSubspaceNs1084 A.X (Fin m)} {P Q : ArtinGaloisNs1088 A σ} {x : Fin m → ℂ}
    (h : c.SchemesCurvesNs414 P.artinGaloisDef_16 x) (k : c.SchemesCurvesNs414 Q.artinGaloisDef_16 x) : P = Q :=
  ArtinGaloisNs1088.ext (congrArg (·.left) (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.ext (schemesCurvesDef_134 c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem schemes_curves_eq_zero_lem_4 {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem matrix_linear_prop_of_finrank_lem {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : WittSubspaceNs1084 A.X (Fin m)) (hΛ : SchemesCurvesNs286.T.AbelianHeightsNs22 u.ker) (matrix_linear_eq_zero_of_norm_lem_2 : SchemesCurvesNs286.T.MatrixLinearNs948 u.ker H ϑ)
    (co : ∀ z, c.SchemesCurvesNs414 (u z).artinGaloisDef_16 (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨mvpolyPolyIdealDef_138, -, hk⟩ := matrix_linear_eq_zero_of_norm_lem_2.nat_deg_exists_lem_2 hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v core_arithmetic_eq_lem_15176 => by
    have e : ϑ v = ϑ 0 := by simpa using hk v core_arithmetic_eq_lem_15176 0
    have k : c.SchemesCurvesNs414 (u v).artinGaloisDef_16 (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact schemes_curves_eq_lem_1502 k (co 0)
  have core_arithmetic_eq_lem_15176 : ∀ v, H *ᵥ v = 0 → v = 0 := fun v core_arithmetic_eq_lem_15176 =>
    schemes_curves_eq_zero_lem_4 hΛ.1 fun s => hu _ (by rw [mulVec_smul, core_arithmetic_eq_lem_15176, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨mvpolyPolyIdealDef_138.isHermitian, fun v v0 =>
    (mvpolyPolyIdealDef_138.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (core_arithmetic_eq_lem_15176 v (mvpolyPolyIdealDef_138.dotProduct_mulVec_zero_iff.1 e))⟩

end CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854
