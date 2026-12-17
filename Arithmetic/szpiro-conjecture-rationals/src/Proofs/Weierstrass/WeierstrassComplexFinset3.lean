module

public import Proofs.Measure.MeasurePrimeCoprime4
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace AuxNs3019.AuxNs2509

def weierstrassDef_61 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem aux_eq_lem_13918 (A B : ℤ) : (weierstrassDef_61 A B).Δ = -16 * aux_sym_2112 A B := by
  simp [weierstrassDef_61, aux_sym_2112, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem aux_eq_lem_10595 (A B : ℤ) [(weierstrassDef_61 A B).IsElliptic] :
    (weierstrassDef_61 A B).j = auxDef_4728 A B := by
  have h : (weierstrassDef_61 A B).Δ ≠ 0 := (weierstrassDef_61 A B).isUnit_Δ.ne_zero
  have h2 : (aux_sym_2112 A B : ℚ) ≠ 0 := by rw [aux_eq_lem_13918] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', aux_eq_lem_13918,
    auxDef_4728]
  simp [weierstrassDef_61, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem complex_eq_lem_171 : (sumDef_165 : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), sumDef_165]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem aux_lem_28736 (A B : ℤ) (hD : aux_sym_2112 A B ≠ 0) :
    aux_sym_8484 A B ^ 2 ∣ aux_sym_9248 A B := by
  unfold aux_sym_8484 aux_sym_9248
  rw [← Finset.prod_pow]
  have hm : ∀ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors, (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B :=
    fun p hp =>
      ⟨Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)),
        Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _))⟩
  rw [Finset.prod_congr rfl (g := fun p : ℕ => if (p : ℤ) ∣ A then p ^ 2 else p)
    fun p hp => by simp [(hm p (Finset.mem_filter.1 hp).1).1]]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, ?_,
    Int.natAbs_ne_zero.2 hD⟩, h2⟩
  refine Int.natCast_dvd.1 (dvd_add ?_ ?_)
  · exact (dvd_pow (hm p h1).1 (by norm_num)).mul_left _
  · exact (dvd_pow (hm p h1).2 (by norm_num)).mul_left _

end AuxNs3019.AuxNs2509
