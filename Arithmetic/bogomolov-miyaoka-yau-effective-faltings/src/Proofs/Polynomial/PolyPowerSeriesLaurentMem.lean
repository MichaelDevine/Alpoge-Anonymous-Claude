import Proofs.Measure.MeasureIntegralMvpoly7
import Proofs.Polynomial.PolyLaurentFilter2

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : AuxStruct209 R g}

theorem mem_of_laurent_lem_6 (cl : AuxNs2638) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.AuxNs91) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := exists_of_laurent_lem_2 y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : aux_decl_402 (ρ p) y = aux_decl_402 (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, eq_of_laurent_ring_hom_lem_6]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => aux_lem_590 _ (aux_mem_lem_286 C j)

theorem laurent_ring_hom_eq_lem (C : AuxStruct209 R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, aux_decl_402 ρ η = aux_sym_36 (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.aux_sym_7455) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.aux_sym_7455) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [eq_of_laurent_ring_hom_lem, HahnSeries.map_coeff, aux_sym_36, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem laurent_eq_of_ring_hom_complex_lem (ρ : R →+* ℂ) (n : ℤ) (c : R) : aux_decl_402 ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [eq_of_laurent_ring_hom_lem]
  · simp [eq_of_laurent_ring_hom_lem, h]

theorem eq_of_poly_laurent_lem (cl : AuxNs2638) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.AuxNs91) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, AuxNs5071 (φ p) (a p) (D.map (ρ p)) (aux_sym_36 (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := laurent_ring_hom_eq_lem C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = aux_decl_402 (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : aux_sym_1508 (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, aux_sym_1508, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, aeval_eq_of_laurent_ring_hom_lem_2, laurent_eq_of_ring_hom_complex_lem, laurent_eq_of_ring_hom_complex_lem, map_one, hη, ← hφ p, ← aeval_eq_lem_38, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, mem_of_laurent_lem_6 cl hρ hC fun p => (h p).subst (a p).2, h⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
