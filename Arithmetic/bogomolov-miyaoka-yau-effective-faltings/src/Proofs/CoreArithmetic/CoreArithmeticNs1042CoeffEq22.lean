import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace CoreArithmeticNs2278

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coeff_eq_lem_22 (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem core_arithmetic_eq_lem_14874 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext k
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, map_sum]

theorem coeff_sum_lt_lem_10 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [coeff_eq_lem_22, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem artin_galois_prop_lem_444 (pl : CoreArithmeticStruct500) (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {M : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    (ρ : R →+* R') : (M.map ρ).CoreArithmeticModelNs :=
  ⟨((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toCoreArithmeticNs2430 hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem polynomial_rings_prop_lem_1996 (pl : CoreArithmeticStruct500) (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {M D : SchemesCurvesNs12 R g n}
    (hM : M.CoreArithmeticModelNs) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.CoreArithmeticNs3540 S b D) (ρ : R →+* R') :
    (M.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, matrix_eq_zero_lem_168⟩, hD, Φ, ⟨hI, core_arithmetic_eq_lem_15176⟩, hΦ⟩ := h
  obtain ⟨Φ', h_step_hyp_48670, h_step_hyp_44736⟩ := ((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have h_step_hyp_42678 := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.toCoreArithmeticNs2430 1 Φ Φ' hD.1 hI h_step_hyp_48670 h_step_hyp_44736
  have h_eq_hyp_8532 := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at h_step_hyp_42678
  have matrix_eq_lem_224 : Φ' ((M.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.toCoreArithmeticNs2430.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b)) = _
    rw [core_arithmetic_eq_lem_14874, h_step_hyp_44736, hΦ, coeff_sum_lt_lem_10]
  refine ⟨⟨⟨fun h hh => ?_, h_eq_hyp_8532.1, hS, Φ', h_step_hyp_42678, matrix_eq_lem_224⟩, h_eq_hyp_8532.2.2.1 hN, ?_⟩,
    artin_galois_prop_lem_444 pl cells hD ρ, Φ', ⟨h_step_hyp_42678, fun i j => ?_⟩, matrix_eq_lem_224⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.toCoreArithmeticNs2430.map ρ).matrix_linear_eq_lem_128
    rw [h_eq_hyp_8532.2.1]
    exact matrix_eq_zero_lem_168.map ρ
  · show ρ (M.val i j) = value_2 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [h_step_hyp_44736, core_arithmetic_eq_lem_15176 i j]
    exact ((((pl R g D.toCoreArithmeticNs2430 hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end CoreArithmeticNs2278

theorem CoreArithmeticNs2278 : IsCoreArithmeticEqPred1816 := by
  intro mvpoly_poly_eventually_lem_40 g n R R' ι _ _ ρ M _ _ hM
  refine ⟨CoreArithmeticNs2278.artin_galois_prop_lem_444 mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442 mvpoly_poly_eventually_lem_40.cells hM ρ,
    fun S b D h => CoreArithmeticNs2278.polynomial_rings_prop_lem_1996 mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442 mvpoly_poly_eventually_lem_40.cells hM h ρ,
    fun M' polynomial_rings_eq_lem_5442 => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_5442.1 a
    exact ⟨ρ ∘ b, CoreArithmeticNs2278.polynomial_rings_prop_lem_1996 mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442 mvpoly_poly_eventually_lem_40.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := polynomial_rings_eq_lem_5442.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
