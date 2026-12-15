import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446AbelianHeights78
import Proofs.AbelianHeights.AbelianHeightsNs446FinrankStruct78
import Proofs.ArtinGalois.ArtinGaloisFramesNs2FramesArtinGaloisNe
import Proofs.ArtinGalois.FArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq
import Proofs.AbelianHeights.FPolyNeZero
import Proofs.CoreArithmetic.FNormEventually24
import Proofs.CoreArithmetic.FMvpolyPolySurj
import Proofs.ArtinGalois.ArtinGaloisNs1862ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1436IdealNormIdeal
import Proofs.ArtinGalois.ArtinGaloisNs3202ProdEq2
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEqPart3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.PolynomialRingsNs2126.ArtinGaloisNs1404

open AbelianHeightsNs446 AbelianHeightsNs446.F AbelianHeightsNs446.G NumberField IsDedekindDomain

def IsFinrankLogLePred6 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], FinrankStruct78 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : ArtinGaloisNs1088 W),
      MatrixLinearNs708 W N T → MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486 < N → ∀ fr : Frame W,
        fr.H ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) * (Core.abelianHeightsDef_240 (MatrixLinearNs650 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem artin_galois_prop_lem_386 (h_le_hyp_9360 : FinrankStruct26) (h_step_hyp_53650 : G.FinrankStruct92) (h_step_hyp_31214 : G.PrimeSpectrumIdealNormIdealStruct18) (val_fld_1424 : LogStruct10) (val_fld_2760 : FinrankLogStruct4) :
    IsFinrankLogLePred6 := by
  intro A B hA K _ _ hU W _ N T h_step_hyp_62178 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := abelian_heights_le_lem_1120 hA B hd
  have h_le_hyp_1950 : 0 < N := h_step_hyp_62178.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  have hK0 : fr.artinGaloisDef_810 ≠ 0 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_zero_lem_422 fr (congrArg Subtype.val h)
  have hK1 : fr.artinGaloisDef_810 ≠ 1 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_lem_22 fr (congrArg Subtype.val h)
  let convexMeasureDef_642 : artinGaloisDef_174 fr.artinGaloisDef_810 := ⟨fr.artinGaloisDef_810, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_step_hyp_49946 : convexMeasureDef_642 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have matrix_linear_le_lem_662 : convexMeasureDef_642 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_finrank_hyp_36 : Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ Module.finrank ℚ (CoreArithmeticNs2718 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (artinGaloisDef_174 fr.artinGaloisDef_810).val.toLinearMap) Subtype.val_injective
  have hd' := h_le_hyp_9360 K W
  have h_log_le_hyp_854 := hU (artinGaloisDef_174 fr.artinGaloisDef_810) (h_finrank_hyp_36.trans hd') convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662
  clear hU
  generalize h_step_hyp_5224 : MatrixLinearNs650 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_9492 := ArtinGaloisFramesNs2.log_le_lem_902 h_le_hyp_1950
  have hM : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) := by
    have : 1 ≤ Core.abelianHeightsDef_240 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight fr.lam + 1 := rfl
  have hh := ArtinGaloisNs1472.witt_subspace_le_lem_930 fr.lam
  have infPlaceFinPlaceDiscrDef : affineHeight convexMeasureDef_642 = affineHeight fr.lam := by
    have a := abelian_heights_eq_lem_3204 (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W) (algebraMap (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W)) convexMeasureDef_642
    have b := abelian_heights_eq_lem_3204 (CoreArithmeticNs2718 W) (AlgebraicClosure K) (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) fr.artinGaloisDef_810
    have a' : affineHeight fr.artinGaloisDef_810 = affineHeight convexMeasureDef_642 := a
    have b' : affineHeight fr.lam = affineHeight fr.artinGaloisDef_810 := b
    exact (b'.trans a').symm
  rw [infPlaceFinPlaceDiscrDef] at h_log_le_hyp_854
  have core_arithmetic_le_lem_1142 : 1 ≤ Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) := Module.finrank_pos
  have hfr := h_step_hyp_53650 (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W) (algebraMap (artinGaloisDef_174 fr.artinGaloisDef_810) (CoreArithmeticNs2718 W)) convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662
  have hr0 := (h_step_hyp_31214 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 h_step_hyp_49946 matrix_linear_le_lem_662).1
  have hR := (h_step_hyp_31214 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 hK0 hK1).1
  have h_eq_hyp_2802 := val_fld_1424 K W N T h_step_hyp_62178 fr
  have h_eq_hyp_8468 := val_fld_2760 K W N T h_step_hyp_62178 fr k hk
  rw [hH] at h_eq_hyp_2802 h_eq_hyp_8468 ⊢
  have h_sum_eq_hyp_18 : (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) * finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 ≤
      (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 := hfr
  generalize Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) = n0 at *
  generalize Module.finrank ℚ (CoreArithmeticNs2718 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_eq_hyp_1548 : (1 : ℝ) ≤ n0 := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_le_hyp_924 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_finrank_hyp_36
  have h_eq_hyp_8226 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_eq_hyp_8468 with h | h | h
  · have : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.abelianHeightsDef_240 k : ℝ) ≤ (Core.abelianHeightsDef_240 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_le_hyp_9492
    nlinarith
  · exfalso
    have h1 := ArtinGaloisFramesNs2.artin_galois_le_lem_2142 k hk
    have h2 : (16 * Core.abelianHeightsDef_240 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.abelianHeightsDef_240 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_le_hyp_3044 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_le_hyp_924 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_eq_hyp_8226 _
      have matrix_linear_eq_lem_12938 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_step_hyp_5224]; exact Nat.le_ceil _
      have combinatoricsGraphDef_634 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have combinatoricsGraphDef_290 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 combinatoricsGraphDef_634) (by linarith)
      have polynomial_rings_prop_lem_1164 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_le_hyp_12066 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_le_hyp_8408 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold linear_recurrence_eq_lem_486; norm_num)) hN)
        exact_mod_cast this
      have h_le_hyp_13218 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_le_hyp_8408 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_le_hyp_13218
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_le_hyp_11840 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_poly_hyp_34 : finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642 ≤ (d' : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 := by nlinarith
    have key := ArtinGaloisFramesNs2.artin_galois_prop_lem_1930 (A * (n0 : ℝ) ^ B) d' k (Core.abelianHeightsDef_240 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810) (finrankLogDef_8 (artinGaloisDef_174 fr.artinGaloisDef_810) convexMeasureDef_642)
      (discrFinrankLogDef (artinGaloisDef_174 fr.artinGaloisDef_810)) (affineHeight fr.lam) (by positivity) (by linarith) h_le_hyp_3044 hk' hM (by positivity) h_le_hyp_12066 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_11840
      h_le_hyp_9492 hh hR h_poly_hyp_34 h_eq_hyp_2802 h h_log_le_hyp_854
    have : 0 ≤ affineHeight fr.lam + 1 := by linarith
    linarith

theorem finrank_le_lem_74 (h_le_hyp_7938 : G.LinearRecurrenceNs82) (h_ne_zero_hyp_1368 : IsFinrankLogLePred6) : IsFinrankLogLePred10 := by
  intro A B hA K _ _ hU W _ N hS
  by_cases hN : N ≤ MatrixLinearNs650 A B (Module.finrank ℚ K) ^ linear_recurrence_eq_lem_486
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := abelian_heights_le_lem_1120 hA B hd
    have h_le_hyp_1950 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_step_hyp_62178 : MatrixLinearNs708 W N T := ⟨h_le_hyp_1950, hT, hσ⟩
    obtain ⟨fr⟩ := poly_ne_zero_lem_42 K W
    have h1 := h_ne_zero_hyp_1368 A B hA K hU W N T h_step_hyp_62178 hN fr
    have hj := ArtinGaloisFramesNs2.artin_galois_eq_lem_82 fr
    have h2 := abelian_heights_eq_lem_3204 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_le_hyp_7938 (AlgebraicClosure K) fr.lam (ArtinGaloisFramesNs2.artin_galois_ne_zero_lem_422 fr) (ArtinGaloisFramesNs2.artin_galois_ne_lem_22 fr)
    rw [← hj, h2] at h3
    exact ArtinGaloisFramesNs2.artin_galois_le_of_log_lem_10 _ hk _ _ _ (ArtinGaloisFramesNs2.log_le_lem_902 h_le_hyp_1950) h3 h1

theorem finrank_le_lem_146 (h0 : IsFinrankLogLePred10) : IsFinrankLePred18 := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N h_step_hyp_39844 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_finrank_le_hyp_106 : (1024 : ℝ) ≤ (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast abelian_heights_le_lem_1120 hA B hd
  have hdk := ArtinGaloisNs1472.abs_le_lem_2072 hA B (Module.finrank ℚ K)
  have h_eq_hyp_2712 := hIE K W N h_step_hyp_39844 hS
  have h_step_hyp_49946 := h0 A B hA K hU W N hS
  generalize linear_recurrence_eq_lem_486 = e at h_step_hyp_49946 ⊢
  set k : ℝ := (MatrixLinearNs650 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [deriv_coeff_nat_deg_le_lem_6]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_step_hyp_49946 with h1 | h2
  · have h_eq_hyp_8490 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have IsConvexMeasureExistsPred82 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have matrix_linear_le_lem_2088 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans matrix_linear_le_lem_2088
    have val_fld_588 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans IsConvexMeasureExistsPred82
    have hZ2 := Real.self_le_rpow_of_one_le val_fld_588 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have norm_le_lem_26 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have infPlaceFinPlaceDiscrDef : 0 ≤ affineHeight W.j := ArtinGaloisNs1472.witt_subspace_le_lem_930 _
    exact ArtinGaloisNs1472.artin_galois_le_of_log_lem_4 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk infPlaceFinPlaceDiscrDef h2 h_eq_hyp_2712

theorem artin_galois_eq_lem_6166 (hA : IsFinrankLePred18) (hIE : IsAbelianHeightsEqPred36) : IsFinrankLePred66 := by
  intro A B hA1 K _ _ hU W _ N abs_eq_lem_1044 hs
  exact hA A B abelianHeightsDef_78 abelianHeightsDef_546 hA1 (by unfold abelianHeightsDef_78; exact one_le_pow₀ (by norm_num)) (by unfold abelianHeightsDef_546; norm_num) hIE
    K hU W N abs_eq_lem_1044 hs

end AbelianHeightsNs446.PolynomialRingsNs2126.ArtinGaloisNs1404

namespace AbelianHeightsNs446.PolynomialRingsNs2126

theorem artin_galois_eq_lem_2706 : AbelianHeightsNs446.IsFinrankLogLePred10 :=
  ArtinGaloisNs1404.finrank_le_lem_74 AbelianHeightsNs446.G.artin_galois_eq_lem_2996
    (ArtinGaloisNs1404.artin_galois_prop_lem_386 AbelianHeightsNs446.F.artin_galois_eq_lem_3592 AbelianHeightsNs446.G.artin_galois_ne_zero_lem_76 AbelianHeightsNs446.G.artin_galois_eq_lem_6640 AbelianHeightsNs446.F.core_arithmetic_eq_lem_17546
      (AbelianHeightsNs446.CoreArithmeticNs3310.core_arithmetic_eq_lem_10470 AbelianHeightsNs446.F.mvpoly_poly_surj_iff_lem))

theorem artin_galois_eq_lem_10400 : AbelianHeightsNs446.IsFinrankLePred18 := ArtinGaloisNs1404.finrank_le_lem_146 artin_galois_eq_lem_2706

theorem artin_galois_eq_lem_7062 : AbelianHeightsNs446.IsFinrankLePred66 := ArtinGaloisNs1404.artin_galois_eq_lem_6166 artin_galois_eq_lem_10400 AbelianHeightsNs446.CoreArithmeticNs3310.core_arithmetic_eq_lem_9402

end AbelianHeightsNs446.PolynomialRingsNs2126
