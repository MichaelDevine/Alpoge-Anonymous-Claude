import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyPowerSeriesNs4

variable {R : Type} [CommRing R]

def powerSeriesLaurentSubalgebraDef (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [AuxNs3968.laurent_alg_hom_eq_lem_28, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem coeff_iff_of_laurent_lem_5 {y : R⸨X⸩} : y ∈ powerSeriesLaurentSubalgebraDef R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma power_series_laurent_eq_lem_4 (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma power_series_laurent_eq_lem_8 {y : R⸨X⸩} (hy : y ∈ powerSeriesLaurentSubalgebraDef R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem coeff_eq_of_laurent_lem_5 {x y : R⸨X⸩} (hx : x ∈ powerSeriesLaurentSubalgebraDef R) (hy : y ∈ powerSeriesLaurentSubalgebraDef R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := power_series_laurent_eq_lem_8 hx
  obtain ⟨q, rfl⟩ := power_series_laurent_eq_lem_8 hy
  rw [← PowerSeries.coe_mul, power_series_laurent_eq_lem_4, power_series_laurent_eq_lem_4, power_series_laurent_eq_lem_4, map_mul]

private lemma aeval_eq_of_mvpoly_lem_3 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma power_series_laurent_eq_lem_11 {σ : Type} {v : σ → R⸨X⸩} (aux_sym_6589 : ∀ i, v i ∈ powerSeriesLaurentSubalgebraDef R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => power_series_laurent_eq_lem_8 (aux_sym_6589 i)
  exact ⟨p, funext hp⟩

theorem aeval_mem_of_mvpoly_laurent_lem {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (aux_sym_6589 : ∀ i, v i ∈ powerSeriesLaurentSubalgebraDef R) : aeval v P ∈ powerSeriesLaurentSubalgebraDef R := by
  obtain ⟨p, rfl⟩ := power_series_laurent_eq_lem_11 aux_sym_6589
  rw [aeval_eq_of_mvpoly_lem_3]
  exact ⟨_, rfl⟩

theorem coeff_aeval_eq_of_mvpoly_lem_15 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (aux_sym_6589 : ∀ i, v i ∈ powerSeriesLaurentSubalgebraDef R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := power_series_laurent_eq_lem_11 aux_sym_6589
  simp only [aeval_eq_of_mvpoly_lem_3, power_series_laurent_eq_lem_4]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem eq_of_laurent_coeff_lem_3 {y : R⸨X⸩} (hy : y ∈ powerSeriesLaurentSubalgebraDef R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ powerSeriesLaurentSubalgebraDef R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := power_series_laurent_eq_lem_8 hy
  rw [power_series_laurent_eq_lem_4] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end aux_sym_5167.aux_sym_7962.AuxNs1513.MvpolyPowerSeriesNs4
