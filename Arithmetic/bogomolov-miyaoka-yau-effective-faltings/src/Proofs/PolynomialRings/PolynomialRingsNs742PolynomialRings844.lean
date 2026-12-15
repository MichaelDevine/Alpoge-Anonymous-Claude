import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs742

variable {R : Type} [CommRing R]

def polynomialRingsDef_844 (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [Genus.matrix_linear_le_lem_1900, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem coeff_iff_lem_48 {y : R⸨X⸩} : y ∈ polynomialRingsDef_844 R ↔ ∀ n < 0, y.coeff n = 0 := by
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

private lemma coeff_exists_lem_10 (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma coeff_mem_lem_60 {y : R⸨X⸩} (hy : y ∈ polynomialRingsDef_844 R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem coeff_eq_lem_278 {x y : R⸨X⸩} (hx : x ∈ polynomialRingsDef_844 R) (hy : y ∈ polynomialRingsDef_844 R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := coeff_mem_lem_60 hx
  obtain ⟨q, rfl⟩ := coeff_mem_lem_60 hy
  rw [← PowerSeries.coe_mul, coeff_exists_lem_10, coeff_exists_lem_10, coeff_exists_lem_10, map_mul]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_6 {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma polynomial_rings_eq_lem_7204 {σ : Type} {v : σ → R⸨X⸩} (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ polynomialRingsDef_844 R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => coeff_mem_lem_60 (core_arithmetic_eq_lem_15176 i)
  exact ⟨p, funext hp⟩

theorem polynomial_rings_mem_of_mvpoly_poly_lem_236 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ polynomialRingsDef_844 R) : aeval v P ∈ polynomialRingsDef_844 R := by
  obtain ⟨p, rfl⟩ := polynomial_rings_eq_lem_7204 core_arithmetic_eq_lem_15176
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_6]
  exact ⟨_, rfl⟩

theorem coeff_eq_of_mvpoly_poly_lem_214 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ polynomialRingsDef_844 R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := polynomial_rings_eq_lem_7204 core_arithmetic_eq_lem_15176
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_6, coeff_exists_lem_10]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem polynomial_rings_exists_of_coeff_lem {y : R⸨X⸩} (hy : y ∈ polynomialRingsDef_844 R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ polynomialRingsDef_844 R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := coeff_mem_lem_60 hy
  rw [coeff_exists_lem_10] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs742
