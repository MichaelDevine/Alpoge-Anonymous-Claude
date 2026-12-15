module
public import Proofs.ArtinGalois.CurvesCardStruct24

@[expose] public section

noncomputable section
namespace Corollaries.Curves

private lemma core_arithmetic_mem_lem_302 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : IsSubadditiveTensorNorm R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem coeff_eq_lem_640 : IsMvpolyPolyCardLePred34 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, core_arithmetic_prop_lem_2620, hout⟩ := hc F M L S n J wt
  have hmem : mvpolyPolyDerivDef_50 u H ∈ S'.V 0 ρ (l + n) :=
    core_arithmetic_prop_lem_2620 0 ρ l (mvpolyPolyDerivDef_50 u H) (fun β => by simpa using hcoeff β) hcard
  have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolyDerivDef_50 u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [mvpolyPolyDerivDef_50, map_pow] using core_arithmetic_mem_lem_302 S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (mvpolyPolyDerivDef_50 u (H ^ p)) deriv_coeff_nat_deg_le_lem_6 β

end Corollaries.Curves
