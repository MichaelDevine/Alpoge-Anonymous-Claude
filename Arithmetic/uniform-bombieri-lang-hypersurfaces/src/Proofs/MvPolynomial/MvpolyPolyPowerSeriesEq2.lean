import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

namespace aux_sym_5167.AuxNs5216.AuxNs6766

def shift {K : Type} [Field K] [CharZero K] {k : ℕ} (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    MvPolynomial (Fin (k + 1)) ℚ →+* PowerSeries K :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp (algebraMap ℚ K))
    (Fin.cons (PowerSeries.C (algebraMap ℚ K a) + PowerSeries.X) fun i => PowerSeries.C (ψ (MvPolynomial.X i)))

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

@[simp] theorem mvpoly_power_series_eq_of_ring_hom_lem_2 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    shift ψ a (MvPolynomial.X 0) = PowerSeries.C (algebraMap ℚ K a) + PowerSeries.X := by
  simp [shift]

@[simp] theorem mvpoly_power_series_eq_of_ring_hom_lem (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) (i : Fin k) :
    shift ψ a (MvPolynomial.X i.succ) = PowerSeries.C (ψ (MvPolynomial.X i)) := by
  simp [shift]

@[simp] theorem power_series_eq_lem_26 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a r : ℚ) :
    shift ψ a (MvPolynomial.C r) = PowerSeries.C (algebraMap ℚ K r) := by
  simp [shift]

private def mvpolyPolyPowerSeriesDef_2 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    Polynomial (MvPolynomial (Fin k) ℚ) →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom (algebraMap ℚ K a)).toRingHom.comp (Polynomial.mapRingHom ψ))

private theorem injective_of_mvpoly_ring_hom_lem (ψ : MvPolynomial (Fin k) ℚ →+* K)
    (hψ : Function.Injective ψ) (a : ℚ) : Function.Injective (mvpolyPolyPowerSeriesDef_2 ψ a) := by
  intro p q h
  simp only [mvpolyPolyPowerSeriesDef_2, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom] at h
  have h' := Polynomial.coe_injective K h
  exact Polynomial.map_injective ψ hψ (Polynomial.taylor_injective _ h')

private theorem aux_eq_lem_526 (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    shift ψ a = (mvpolyPolyPowerSeriesDef_2 ψ a).comp (MvPolynomial.finSuccEquiv ℚ k).toRingEquiv.toRingHom := by
  have hC : ∀ r : ℚ, ψ (MvPolynomial.C r) = algebraMap ℚ K r := fun r =>
    RingHom.congr_fun (RingHom.ext_rat (ψ.comp MvPolynomial.C) (algebraMap ℚ K)) r
  apply MvPolynomial.ringHom_ext
  · intro r
    have he : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    simp [mvpolyPolyPowerSeriesDef_2, he, hC]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mvpolyPolyPowerSeriesDef_2, MvPolynomial.finSuccEquiv_X_zero, add_comm]
    · simp [mvpolyPolyPowerSeriesDef_2, MvPolynomial.finSuccEquiv_X_succ]

theorem aux_injective_lem_318 (ψ : MvPolynomial (Fin k) ℚ →+* K)
    (hψ : Function.Injective ψ) (a : ℚ) : Function.Injective (shift ψ a) := by
  rw [aux_eq_lem_526]
  exact (injective_of_mvpoly_ring_hom_lem ψ hψ a).comp (MvPolynomial.finSuccEquiv ℚ k).injective

end aux_sym_5167.AuxNs5216.AuxNs6766
