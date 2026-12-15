import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs1870

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem core_arithmetic_iff_lem_1004 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (a : F) :
    φ.σ a ∈ (P.convex_measure_le_lem_14 φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def coreArithmeticDef_1792 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) :
    P.R ≃+* (P.convex_measure_le_lem_14 φ).R where
  toFun x := ⟨φ.σ x, (core_arithmetic_iff_lem_1004 φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem core_arithmetic_eq_lem_20686 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (a : F) :
    (P.convex_measure_le_lem_14 φ).IsIdealAbsExistsPred6 (φ.σ a) = P.IsIdealAbsExistsPred6 a := by
  unfold Place.IsIdealAbsExistsPred6
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      coreArithmeticDef_1792 φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.convex_measure_le_lem_14 φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (coreArithmeticDef_1792 φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (core_arithmetic_iff_lem_1004 φ P a).mp h
    exact ⟨ha, (deriv_coeff_nat_deg_le_lem_6 ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(core_arithmetic_iff_lem_1004 φ P a).mpr ha, (deriv_coeff_nat_deg_le_lem_6 ha).mp hn⟩

private theorem core_arithmetic_eq_lem_24708 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (a : F) :
    (P.convex_measure_le_lem_14 φ).nat_deg_exists_lem (φ.σ a) = P.nat_deg_exists_lem a := by
  unfold Place.nat_deg_exists_lem
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, core_arithmetic_eq_lem_20686, core_arithmetic_eq_lem_20686]
  simp only [core_arithmetic_iff_lem_1004]

private theorem core_arithmetic_iff_lem_170 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (n : ℤ) (a : F) :
    (P.convex_measure_le_lem_14 φ).suppSumProdDef n (φ.σ a) ↔ P.suppSumProdDef n a := by
  unfold Place.suppSumProdDef
  rw [core_arithmetic_eq_lem_24708]
  simp

private theorem core_arithmetic_eq_lem_5622 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (P : Place k F) {a : F} {c d : k} (hc : P.suppSumProdDef 1 (a - algebraMap k F c))
    (hd : P.suppSumProdDef 1 (a - algebraMap k F d)) : c = d := by
  have h := P.matrix_linear_eq_lem_4472 hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.abs_eq_zero_lem_240 hC h)

private theorem core_arithmetic_eq_lem_3560 [MatrixLinearNs232 k F] (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) (a : F) :
    (P.convex_measure_le_lem_14 φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.convex_measure_le_lem_14 φ).suppSumProdDef 1 (φ.σ a - algebraMap k F' c) ↔
      P.suppSumProdDef 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, core_arithmetic_iff_lem_170]
  unfold Place.val
  by_cases h : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.convex_measure_le_lem_14 φ).suppSumProdDef 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      core_arithmetic_eq_lem_5622 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.convex_measure_le_lem_14 φ).suppSumProdDef 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end CoreArithmeticNs1870

theorem core_arithmetic_eq_lem_9776 : IsArtinGaloisEqPred112 := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨CoreArithmeticNs1870.core_arithmetic_eq_lem_24708 φ P f, CoreArithmeticNs1870.core_arithmetic_eq_lem_3560 hM hA hC φ P f⟩

end Arithmetic2.CoreArithmeticNs3662
