module
public import Proofs.PolynomialRings.PolynomialRingsNs944PolynomialRingsStruct122

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs944

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

theorem lin_indep_eq_lem_50 (hB : MatrixLinearRelationsNs) {T : Fin g → F} (h : AlgebraicIndependent ArtinGaloisStruct462 T) :
    LinearIndependent F fun i => KaehlerDifferential.D ArtinGaloisStruct462 F (T i) := by
  by_contra hn
  apply ((hB ArtinGaloisStruct462 F g T).2.1.1 h)
  simp only [sum_eq_lem_32, one_smul]
  exact (exteriorPower.ιMulti F g).map_linearDependent _ hn

public theorem schemes_curves_eq_lem_2208 : PolynomialRingsStruct122 := by
  intro F _ _ s v g T hB core_arithmetic_eq_lem_15176 hT
  obtain ⟨-, -, D, hD⟩ := (hB ArtinGaloisStruct462 F g T).2.2 hT.basis
  have hli := lin_indep_eq_lem_50 hB hT.basis.1
  have coeff : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D ArtinGaloisStruct462 F f = ∑ j, a j • KaehlerDifferential.D ArtinGaloisStruct462 F (T j) → ∀ j, D j f = a j := by
    intro f a ha j
    have := Fintype.linearIndependent_iff.1 hli (fun j => D j f - a j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← ha, sub_self])
    exact sub_eq_zero.1 (this j)
  have hint : ∀ j f, v f ≤ 1 → v (D j f) ≤ 1 := by
    intro j f hf
    obtain ⟨a, ha, hda⟩ := hT.span f hf
    rw [coeff f a hda j]
    exact ha j
  refine ⟨D, fun i j =>
    coeff (T i) (fun j => if i = j then 1 else 0) (by simp [ite_smul, Finset.sum_ite_eq]) j, hint, fun j f hf => ?_⟩
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · simp [core_arithmetic_eq_zero_lem_46]
  obtain ⟨K, π, hSK, -, nat_deg_lt_fld_2, h_step_hyp_15080, zmodDef_48⟩ := core_arithmetic_eq_lem_15176.level {f}
  obtain ⟨n, hn⟩ := zmodDef_48 f (hSK (by simp)) core_arithmetic_eq_zero_lem_46
  have polynomial_rings_eq_lem_1442 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2)
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ polynomial_rings_eq_lem_1442 h_step_hyp_15080).1 (hn ▸ hf)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  rw [zpow_natCast] at hn
  have hm : m ≠ 0 := by omega
  have hc : π ^ m ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
  have hvc : v (algebraMap ArtinGaloisStruct462 F (π ^ m)) = s.v π ^ m := by rw [core_arithmetic_eq_lem_15176.const, map_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = (algebraMap ArtinGaloisStruct462 F (π ^ m))⁻¹ * f := ⟨_, rfl⟩
  have hfu : f = π ^ m • u := by
    rw [Algebra.smul_def, hu, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc), one_mul]
  have hu1 : v u ≤ 1 := by
    rw [hu, map_mul, map_inv₀, hvc, hn, inv_mul_cancel₀ (pow_ne_zero _ polynomial_rings_eq_lem_1442.ne')]
  rw [hfu, (D j).map_smul, Algebra.smul_def, map_mul, hvc]
  calc s.v π ^ m * v (D j u) ≤ s.v π ^ m * 1 := mul_le_mul_of_nonneg_left (hint j u hu1) zero_le
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ polynomial_rings_eq_lem_1442.le h_step_hyp_15080 hm

end Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs944
