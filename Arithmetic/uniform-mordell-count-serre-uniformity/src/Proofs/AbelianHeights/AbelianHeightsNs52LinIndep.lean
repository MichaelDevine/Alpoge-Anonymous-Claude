module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

namespace AbelianHeightsNs568

theorem lin_indep_prop_lem (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def matrixLinearDef_614 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, lin_indep_prop_lem L hu⟩

theorem abelian_heights_iff_lem_134 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (matrixLinearDef_614 L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, matrixLinearDef_614]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def abelianHeightsDef_394 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (matrixLinearDef_614 L hu).lattice where
  toFun l := ⟨u * l, (abelian_heights_iff_lem_134 L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (abelian_heights_iff_lem_134 L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem abelian_heights_prop_of_sum_lem (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (matrixLinearDef_614 L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((abelianHeightsDef_394 L hu).tsum_eq (fun l => f l)).symm

end AbelianHeightsNs568

open AbelianHeightsNs568 in
theorem abelian_heights_eq_lem_2344 : AbelianHeightsNs568 := by
  intro L u hu
  refine ⟨matrixLinearDef_614 L hu, rfl, rfl, abelian_heights_iff_lem_134 L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, abelian_heights_prop_of_sum_lem L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, abelian_heights_prop_of_sum_lem L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      abelian_heights_prop_of_sum_lem L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      abelian_heights_prop_of_sum_lem L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
