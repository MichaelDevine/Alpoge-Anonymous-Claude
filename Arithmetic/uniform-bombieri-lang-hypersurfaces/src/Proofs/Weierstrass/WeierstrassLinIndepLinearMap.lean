module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

namespace AuxNs6743

theorem lin_indep_of_complex_lem (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def complexDef_244 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, lin_indep_of_complex_lem L hu⟩

theorem iff_of_complex_lem_95 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (complexDef_244 L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, complexDef_244]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def auxDef_6008 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (complexDef_244 L hu).lattice where
  toFun l := ⟨u * l, (iff_of_complex_lem_95 L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (iff_of_complex_lem_95 L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem sum_eq_of_complex_lem_20 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (complexDef_244 L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((auxDef_6008 L hu).tsum_eq (fun l => f l)).symm

end AuxNs6743

open AuxNs6743 in
theorem aux_lem_24293 : AuxNs6743 := by
  intro L u hu
  refine ⟨complexDef_244 L hu, rfl, rfl, iff_of_complex_lem_95 L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, sum_eq_of_complex_lem_20 L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, sum_eq_of_complex_lem_20 L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      sum_eq_of_complex_lem_20 L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      sum_eq_of_complex_lem_20 L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end AuxNs3019.AuxNs6114.AuxNs791
