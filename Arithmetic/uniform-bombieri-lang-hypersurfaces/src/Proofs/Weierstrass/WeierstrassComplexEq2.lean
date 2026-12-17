module
public import Proofs.Weierstrass.WeierstrassComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

private theorem eq_of_weierstrass_complex_lem_3 (hF : weierstrassComplexDef_18) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : weierstrassComplexDef_10 W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    aux_sym_8733 W L z = aux_sym_8733 W L w := by
  have hzw := eq_of_complex_lem_104 hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (iff_of_complex_lem_109 hF hL _).2 h, add_zero] at hzw

theorem eq_zero_of_weierstrass_complex_lem_2 (hF : weierstrassComplexDef_18) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun aux_sym_1303 : Fin n × Fin n =>
    aux_sym_8733 W L (((aux_sym_1303.1 : ℕ) : ℂ) * L.ω₁ / n + ((aux_sym_1303.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := aux_surjective_lem_66 hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← iff_of_complex_lem_109 hF hL, ← nsmul_eq_mul]
    have aux_sym_5060 := map_nsmul (complexDef_458 hF hL) n z
    exact aux_sym_5060.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have aux_sym_10309 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have aux_sym_989 := Int.emod_nonneg b hn'
  have aux_sym_4153 := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply eq_of_weierstrass_complex_lem_3 hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg aux_sym_989]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end AuxNs3019
