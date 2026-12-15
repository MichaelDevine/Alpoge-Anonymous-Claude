module

public import Proofs.ConvexMeasure.ConvexMeasureNs782WittSubspace222
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

def zetaLseriesDef_12 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem zeta_lseries_eq_lem_76 (A B : ℤ) : (zetaLseriesDef_12 A B).Δ = -16 * wittSubspaceDef_222 A B := by
  simp [zetaLseriesDef_12, wittSubspaceDef_222, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem zeta_lseries_eq_lem_64 (A B : ℤ) [(zetaLseriesDef_12 A B).IsElliptic] :
    (zetaLseriesDef_12 A B).j = convexMeasureDef_296 A B := by
  have h : (zetaLseriesDef_12 A B).Δ ≠ 0 := (zetaLseriesDef_12 A B).isUnit_Δ.ne_zero
  have h2 : (wittSubspaceDef_222 A B : ℚ) ≠ 0 := by rw [zeta_lseries_eq_lem_76] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', zeta_lseries_eq_lem_76,
    convexMeasureDef_296]
  simp [zetaLseriesDef_12, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem riemann_zeta_ne_zero_lem_2 : (sumDef_466 : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), sumDef_466]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem zeta_lseries_dvd_lem_6 (A B : ℤ) (hD : wittSubspaceDef_222 A B ≠ 0) :
    IsProdLePred18 A B ^ 2 ∣ IsProdLePred24 A B := by
  unfold IsProdLePred18 IsProdLePred24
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

end Corollaries.ConvexMeasureNs782
