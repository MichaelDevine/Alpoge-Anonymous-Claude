import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

theorem artin_galois_mem_lem_50 {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem artin_galois_finite_lem_52 {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have h_step_hyp_46572 : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have h_step_hyp_10830 : ι x = φ := rfl
  have h_step_hyp_282 : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, h_step_hyp_46572⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, h_step_hyp_46572⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← h_step_hyp_282, ← map_pow, hy, ← aeval_algHom_apply, h_step_hyp_10830]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have mvpoly_poly_coeff_eq_lem_106 : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, h_step_hyp_10830, h_step_hyp_282] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have h_eq_hyp_6036 := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, h_step_hyp_46572⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (mvpoly_poly_coeff_eq_lem_106 f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have core_arithmetic_eq_lem_7230 : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, h_step_hyp_46572⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (mvpoly_poly_coeff_eq_lem_106 z))
    have h_mem_hyp_3364 : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 h_mem_hyp_3364
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => core_arithmetic_eq_lem_7230 z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem artin_galois_ne_zero_lem_588 : IsWittSubspaceEqPred722 := by
  intro b matrix_linear_exists_lem_138 sumDef_340 core_arithmetic_exists_lem_1364 ideal_prime_card_le_lem κ K K' _ _ _ _ _ _ _ n t x y h_step_hyp_35818 hn hnd hH
  have core_arithmetic_eq_lem_23628 : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : IsFinrankEventuallyPred κ K 2 := b.val_fld_3154 κ K 2 (mvpolyPolyAbsDef t) x y ((b.val_fld_2098 κ t core_arithmetic_eq_lem_23628).1 ht) hH
  obtain ⟨⟨i, j, log_height_le_lem_26, hoff⟩, q, ⟨s, hs⟩, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := ideal_prime_card_le_lem κ K t x y hnd hH
  set f := SchemesCurvesNs32 (algebraMap κ K t) x y with hf
  have core_arithmetic_le_lem_1142 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, core_arithmetic_lt_lem_364, h_step_hyp_7754, h_step_hyp_19274⟩ := log_height_le_lem_26
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact core_arithmetic_eq_zero_lem_46 (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have h_step_hyp_30152 : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have h_eq_hyp_9560 := h_step_hyp_30152 j
    have h_step_hyp_40996 := h_step_hyp_30152 i
    rw [core_arithmetic_lt_lem_364] at h_eq_hyp_9560
    rw [hif] at h_step_hyp_40996
    push_cast at h_eq_hyp_9560 h_step_hyp_40996
    set matrixLinearDef_776 := (j h).order
    set sum_mem_lem_736 := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast core_arithmetic_le_lem_1142
    have h_norm_lt_hyp_44 : (0 : ℤ) < d := by exact_mod_cast hd
    have h_lt_hyp_622 : (d : ℤ) < n := by exact_mod_cast hdn
    have h_eq_hyp_2536 : (n : ℤ) * matrixLinearDef_776 = -4 * d := by linarith
    have h_eq_hyp_9660 : (n : ℤ) * sum_mem_lem_736 = 4 * d := by linarith
    have hsum : sum_mem_lem_736 = -matrixLinearDef_776 := by
      have : (n : ℤ) * (sum_mem_lem_736 + matrixLinearDef_776) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : matrixLinearDef_776 < 0 := by nlinarith
    have hgt : -4 < matrixLinearDef_776 := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi h_step_hyp_54458
      refine ⟨artin_galois_mem_lem_50 P h (2 * n) (by omega) ?_,
        artin_galois_mem_lem_50 P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (h_step_hyp_7754 P hP hPi h_step_hyp_54458) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (h_step_hyp_19274 P hP hPi h_step_hyp_54458) _
    have hPL := (b.prime_abs_eq_lem κ K 2 i hK hi1).2
    have h_step_hyp_42838 : IsArtinGaloisExistsPred56 j h := by
      intro P hP h_step_hyp_54458
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi h_step_hyp_54458).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h h_step_hyp_42838
    have h3 : matrixLinearDef_776 = -3 := by omega
    have hg : IsArtinGaloisExistsPred56 j (f * h⁻¹) := by
      intro P hP h_step_hyp_54458
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (h_step_hyp_7754 P hP hPi h_step_hyp_54458) (hPf P hP hPi h_step_hyp_54458).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero core_arithmetic_eq_zero_lem_46 (inv_ne_zero infPlaceFinPlaceDiscrDef)))
          ((map_ne_zero i).2 infPlaceFinPlaceDiscrDef)
        rw [← map_mul, inv_mul_cancel_right₀ infPlaceFinPlaceDiscrDef, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero core_arithmetic_eq_zero_lem_46 (inv_ne_zero infPlaceFinPlaceDiscrDef)))
      ((map_ne_zero j).2 infPlaceFinPlaceDiscrDef)
    rw [← map_mul, inv_mul_cancel_right₀ infPlaceFinPlaceDiscrDef, core_arithmetic_lt_lem_364] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', h_step_hyp_58994, -, -⟩ := sumDef_340 κ K K' n f w q 1 hn hw one_ne_zero polynomial_rings_eq_lem_1442 (by rw [polynomial_rings_eq_lem_774, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [h_step_hyp_58994, hs]⟩
    have hfd := artin_galois_finite_lem_52 (mvpolyPolyAbsDef t) x y f w n core_arithmetic_le_lem_1142 hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := matrix_linear_exists_lem_138 κ K' (algebraMap K K' x) j' hfd hunif
    have he := core_arithmetic_exists_lem_1364 κ K K' 2 g' n 4 f w i j h_step_hyp_35818 hn hK log_height_le_lem_26 hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end Arithmetic2.MilnorWood.ArtinGaloisNs490
