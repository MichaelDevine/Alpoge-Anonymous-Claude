import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.WittSubspace.PolynomialRingsNs52HeightWittSubspaceLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70 Arithmetic2.V.WittSubspaceNs60
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open Fintype (card)

namespace WittSubspaceHeightNs2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_948 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : MatrixLinearNs402 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : MatrixLinearNs402 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := WittSubspaceWeightNs6.supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_step_hyp_61424 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := WittSubspaceWeightNs6.supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_le_hyp_5052 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_le_hyp_5052, h_step_hyp_61424, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem finrank_le_lem_330 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have h := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith

end WittSubspaceHeightNs2

open WittSubspaceHeightNs2 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2 Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6 in
theorem polynomial_rings_eq_lem_3074 : WittSubspaceHeightNs2 := by
  intro scale denominator G G' hGG' computable_eq_lem_998 merge mvpolyPolyDef_368 input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    h_step_hyp_44322 h_step_hyp_44314 hsize hcover hδ val_fld_5594 hr
  classical
  have hG := hGG'.1
  have house := Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have prop_fld_1244 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_step_hyp_6708, h_step_hyp_32674, h_step_hyp_42096, hpres⟩ := mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (witt_subspace_prop_lem_346 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (witt_subspace_prop_lem_346 hcover (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_32674 (by omega))
    (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega))
  obtain ⟨MatrixLinearNs942, h_eq_hyp_5310⟩ : ∃ MatrixLinearNs942 : ℕ, MatrixLinearNs942 = IsWittSubspaceLePred62 G g := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1586, h_step_hyp_3968, h_eq_hyp_1912⟩ := merge ζ φ (n * k) (MatrixLinearNs942 + g * g + g) (MatrixLinearNs942 : ℝ) (by omega)
    (by exact_mod_cast (show MatrixLinearNs942 ≤ MatrixLinearNs942 + g * g + g by omega))
  obtain ⟨km, artin_galois_eq_lem_8704⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + MatrixLinearNs1586 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have h_step_hyp_20286 : card (σ ⊕ ν) ≤ g := by omega
  have h_le_hyp_6776 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have h_step_hyp_47366 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul h_step_hyp_20286 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_le_hyp_916 : k + 1 ≤ km := by omega
  have h_lt_hyp_722 : 0 < km := by omega
  have h_le_hyp_13218 : (MatrixLinearNs1586 : ℝ) ≤ km := by exact_mod_cast (show MatrixLinearNs1586 ≤ km by omega)
  have h_le_hyp_4526 : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have h_card_le_hyp_420 : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have h_le_hyp_3980 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_lt_hyp_1962 : (0 : ℝ) < km := by exact_mod_cast h_lt_hyp_722
  have h_step_hyp_55174 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_lt_hyp_1962 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_le_hyp_3980 prop_fld_1244.le, hδ]
  obtain ⟨polynomialRingsDef_390, h_le_hyp_15442⟩ : ∃ polynomialRingsDef_390 : ℕ, polynomialRingsDef_390 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_step_hyp_21298 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_9642 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_step_hyp_35240, h_le_hyp_9262, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ) den num
    WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n km e polynomialRingsDef_390 r hn h_lt_hyp_722
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega))
    (by
      have : (g : ℝ) ≤ polynomialRingsDef_390 := by exact_mod_cast (show g ≤ polynomialRingsDef_390 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_lt_hyp_798 : 0 < h_step_hyp_35240 := by
    by_contra h
    have : (G polynomialRingsDef_390 : ℝ) * h_step_hyp_35240 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_le_hyp_9262, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G polynomialRingsDef_390 + (4 * MatrixLinearNs1586 + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G polynomialRingsDef_390 ≤ G' g ∧ T ≤ G' g := by
    have convexMeasureDef_642 : g ≤ G^[0] g := le_rfl
    have prop_fld_1360 : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show g + 1 ≤ G g; omega
    have h_step_hyp_9674 : 1 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show 1 ≤ G g; omega
    have h_le_hyp_9598 : 2 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; show 2 ≤ G g; omega
    have h_le_hyp_12616 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_le_hyp_10962 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
    have h_le_hyp_6092 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.artin_galois_le_of_nat_deg_lem l1 h_le_hyp_9598
    have core_arithmetic_exists_lem_1208 := hG.artin_galois_le_of_nat_deg_lem l1 h_le_hyp_12616
    have a1 := (abelian_heights_le_lem_614 hG prop_fld_1360 sq).2
    have a2 := (abelian_heights_le_lem_614 hG convexMeasureDef_642 l1).2
    have a3 := (abelian_heights_le_lem_614 hG h_step_hyp_9674 a1).1
    have polynomial_rings_le_lem_1128 := (abelian_heights_le_lem_614 hG a3 a2).1
    have polynomial_rings_le_lem_1056 := (abelian_heights_le_lem_614 hG l1 polynomial_rings_le_lem_1128).2
    have polynomial_rings_exists_lem_148 := (le_of_eq h_eq_hyp_5310).trans (abelian_heights_le_lem_614 hG polynomial_rings_le_lem_1056 a1).1
    have mvpoly_poly_eq_lem_1986 := (abelian_heights_le_lem_614 hG convexMeasureDef_642 convexMeasureDef_642).2
    have polynomial_rings_eq_lem_3516 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG polynomial_rings_exists_lem_148 mvpoly_poly_eq_lem_1986).1 convexMeasureDef_642).1
    have nm := h_step_hyp_3968.trans (hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_3516)
    have c2 := hG.abelian_heights_le_lem_2 (abelian_heights_le_lem_614 hG convexMeasureDef_642 mvpoly_poly_eq_lem_1986).1
    have combinatoricsGraphDef_634 := hG.abelian_heights_le_lem_2 (abelian_heights_le_lem_614 hG c2 convexMeasureDef_642).1
    have h_eq_hyp_3716 := (le_of_eq artin_galois_eq_lem_8704).trans (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG combinatoricsGraphDef_634 nm).1 core_arithmetic_exists_lem_1208).1
    have h_eq_hyp_4216 := (le_of_eq h_le_hyp_15442).trans (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG h_eq_hyp_3716 c2).1 (abelian_heights_le_lem_614 hG h_le_hyp_10962 sq).2).1
    have f1 := hG.abelian_heights_le_lem_2 h_eq_hyp_4216
    have matrix_linear_le_lem_2088 : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (abelian_heights_le_lem_614 hG h_le_hyp_6092 h_le_hyp_12616).1
    have matrix_linear_lt_lem_352 := (abelian_heights_le_lem_614 hG matrix_linear_le_lem_2088 f1).2
    have matrix_linear_eq_lem_1684 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG h_le_hyp_12616 nm).2 h_step_hyp_9674).1
    have t10 := (abelian_heights_le_lem_614 hG (abelian_heights_le_lem_614 hG matrix_linear_lt_lem_352 (abelian_heights_le_lem_614 hG matrix_linear_eq_lem_1684 convexMeasureDef_642).2).1 h_step_hyp_9674).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ : ∃ IsCoreArithmeticExistsPred468 : ℝ, IsCoreArithmeticExistsPred468 = min 1 (min (h_step_hyp_35240 / (card γ + 3)) (δ / (4 * MatrixLinearNs1586 + 1))) := ⟨_, rfl⟩
  have h_lt_hyp_950 : 0 < IsCoreArithmeticExistsPred468 := by rw [h_lt_hyp_894]; positivity
  have h_le_hyp_13988 : IsCoreArithmeticExistsPred468 ≤ 1 := by rw [h_lt_hyp_894]; exact min_le_left _ _
  have h_le_hyp_316 : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 / (card γ + 3) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_le_hyp_6010 : IsCoreArithmeticExistsPred468 ≤ δ / (4 * MatrixLinearNs1586 + 1) := by
    rw [h_lt_hyp_894]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_ne_zero_hyp_1938 : (0 : ℝ) < card γ + 3 := by positivity
  have h_lt_hyp_1470 : (0 : ℝ) < 4 * MatrixLinearNs1586 + 1 := by positivity
  have h_card_le_hyp_18 : ((card γ : ℝ) + 2) * IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := by
    have := (le_div_iff₀ h_ne_zero_hyp_1938).mp h_le_hyp_316
    linarith
  have h_le_hyp_186 : 4 * (MatrixLinearNs1586 : ℝ) * IsCoreArithmeticExistsPred468 ≤ δ := by
    have := (le_div_iff₀ h_lt_hyp_1470).mp h_le_hyp_6010
    linarith
  have h_le_hyp_6942 : IsCoreArithmeticExistsPred468 ≤ h_step_hyp_35240 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [h_card_le_hyp_18, this, h_lt_hyp_950]
  have h_le_hyp_6354 : 1 ≤ (G' g : ℝ) * IsCoreArithmeticExistsPred468 := by
    have hTR : (T : ℝ) = (card γ + 3) * G polynomialRingsDef_390 + (4 * MatrixLinearNs1586 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have val_fld_5822 : 1 ≤ (T : ℝ) * IsCoreArithmeticExistsPred468 := by
      rw [h_lt_hyp_894, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G polynomialRingsDef_390 + (4 * MatrixLinearNs1586 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_ne_zero_hyp_1938, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_le_hyp_9262 h_ne_zero_hyp_1938.le
        have h2 : (0 : ℝ) ≤ ((4 * MatrixLinearNs1586 + 1) * g + 1) * h_step_hyp_35240 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_lt_hyp_1470, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_lt_hyp_1470.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G polynomialRingsDef_390 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact val_fld_5822.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) h_lt_hyp_950.le)
  have h_le_hyp_11490 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at h_le_hyp_6354; linarith
    · exact h
  refine ⟨IsCoreArithmeticExistsPred468, h_le_hyp_6354, ?_⟩
  intro F _ _ J c t ϑ a b h_step_hyp_22378 hI hc h_ne_hyp_304 val_fld_2606 hD witt_subspace_prop_of_mvpoly_poly_lem_138 hβ hfin hinf horder
  have hs1 : 1 ≤ mvpolyPolyIdealDef_30 (G' g) F := ((scale F).2 (G' g)).1
  have hfE : finrankLogDef_14 F ≤ mvpolyPolyIdealDef_30 (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ h_le_hyp_11490
  have h_lt_hyp_1466 : 0 < J := by
    by_contra h
    have : IsCoreArithmeticExistsPred468 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_950.le (not_lt.mp h)
    linarith only [this, h_step_hyp_22378, hs1]
  have h_le_hyp_4602 : IsCoreArithmeticExistsPred468 * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_13988
  have hJ1 : 1 ≤ J := by linarith only [h_le_hyp_4602, h_step_hyp_22378, hs1]
  have h_le_hyp_7156 : finrankLogDef_14 F ≤ IsCoreArithmeticExistsPred468 * J := hfE.trans h_step_hyp_22378
  have h_le_hyp_12784 : finrankLogDef_14 F ≤ J := h_le_hyp_7156.trans h_le_hyp_4602
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_step_hyp_36114 : (0 : ℝ) ≤ g * J := by positivity
  have h_abs_le_hyp_124 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right val_fld_5594 h_lt_hyp_1466.le
  have h_le_hyp_7098 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_lt_hyp_1466]
  have prop_fld_2202 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, h_le_hyp_4602, h_step_hyp_36114]
  have h_step_hyp_16722 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_ne_hyp_304 l).trans (h_abs_le_hyp_124.trans h_le_hyp_7098)
  have h_le_hyp_12176 : ht ϑ ≤ (g + 1) * J := val_fld_2606.trans (h_abs_le_hyp_124.trans h_le_hyp_7098)
  have hz : ∀ f i, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ (MatrixLinearNs942 : ℝ) * J := fun f i => by
    rw [h_eq_hyp_5310]; exact witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176
  have h_step_hyp_19736 : ∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ (MatrixLinearNs942 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_eq_hyp_5310]; exact witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ prop_fld_2202 h_step_hyp_16722 h_le_hyp_12176⟩
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, absDef_186, h_step_hyp_56928, h_step_hyp_51818, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, convex_measure_eq_lem_4552, h_step_hyp_4570, h_step_hyp_57718, polynomial_rings_le_lem_1006⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (IsCoreArithmeticExistsPred468 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, IsCoreArithmeticExistsPred468 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (h_ne_hyp_304 l).trans h_abs_le_hyp_124
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_5226 : ∑ g ∈ Finset.univ, ht (c g) + 2 * finrankLogDef_14 F ≤ h_step_hyp_35240 * J := by
    have := mul_le_mul_of_nonneg_right h_card_le_hyp_18 h_lt_hyp_1466.le
    nlinarith only [hSc, h_le_hyp_7156, this]
  have h_sum_mem_hyp_92 : ∑ g ∈ Finset.univ, ht (c g) + 2 * finrankLogDef_14 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right h_card_le_hyp_420 h_lt_hyp_1466.le
    have h2 : (card γ : ℝ) * (IsCoreArithmeticExistsPred468 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left h_le_hyp_4602 (Nat.cast_nonneg _)
    nlinarith only [hSc, h_le_hyp_12784, h1, h2]
  have h_step_hyp_23630 : ∑ l ∈ Finset.univ, ht (t l) + 2 * finrankLogDef_14 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_4526 h_lt_hyp_1466.le
    nlinarith only [hSt, h_le_hyp_12784, this]
  obtain ⟨nn, ww, polynomialRingsDef_766, gg, U, M, μ, h_lt_hyp_1802, h_step_hyp_44584, h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, h_le_hyp_6554, h_le_hyp_5316, prop_fld_1538, h_step_hyp_33772, h_step_hyp_31348, hS0, coreArithmeticDef_2274, hnorm⟩ :=
    h_eq_hyp_1912 F J (fun f i => mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D)
      (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b h_le_hyp_12784 hz h_step_hyp_19736 hfin hinf
  obtain ⟨linear_recurrence_eq_lem_96, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((house F).2 x 0).2.2.2.1
  have h_lt_hyp_468 : 0 ≤ h_lt_hyp_1802 := (h_step_hyp_46088 _).trans (h_step_hyp_41738 linear_recurrence_eq_lem_96 true).2.1
  let x : WittSubspaceNs64 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt convex_measure_eq_lem_4552)
    (Sum.elim (fun q => if q.2 = 2 then polynomialRingsDef_766 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : WittSubspaceStruct6 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let submoduleDef_176 : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim polynomial_rings_eq_of_matrix_lem_166 absDef_186
  let τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_hyp_44584 / J else if q.2 = 3 then (km : ℝ) else h_lt_hyp_1802 / J)
        (fun j => if j = 0 then (km : ℝ) else logHeightFinrankDef_2 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_lt_hyp_1802 / J)
  have hxd : ∀ f s, x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = polynomialRingsDef_766 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).1) witt_subspace_prop_of_mvpoly_poly_lem_138
  dsimp only at hP
  obtain ⟨h_step_hyp_15726, -, h_step_hyp_18180⟩ := hP
  have h_step_hyp_20798 := fun j s => sum_prod_eq_lem_186 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (abelianHeightsDef_36 c t 𝒜.D)
    (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ (n * k)
      / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (polynomialRingsDef_766 f : F) * nn f true ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have val_fld_3972 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ (n * k)
      / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have coeff_ne_zero_of_val_lem : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_hyp_15726.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_56928)
    · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_4570)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (h_step_hyp_41738 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_le_hyp_6554)
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem prop_fld_1538)
    · rw [h_step_hyp_20798, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 hS0)
  have hden : algebraMap (𝓞 F) F (abelianHeightsDef_36 c' x den) =
      abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := abelian_heights_eq_of_mvpoly_poly_lem_82 _ _ _
  have hrel := (h_step_hyp_18180 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show abelianHeightsDef_36 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) := ((h_step_hyp_41738 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_hyp_20798, h_step_hyp_20798, hS, val_fld_3972]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f)) * coreArithmeticDef_2274⟩
  have h_le_hyp_380 : (MatrixLinearNs1586 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_le_hyp_13218 h_lt_hyp_1466.le
  have matrix_linear_exists_lem_288 : MvpolyPolyStruct200 den num km (G polynomialRingsDef_390) h_step_hyp_35240 J c' submoduleDef_176 τ polynomial_rings_eq_of_matrix_lem_166 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G polynomialRingsDef_390)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right h_le_hyp_6942 h_lt_hyp_1466.le
      linarith only [hmono, h_step_hyp_22378, this]
    · intro o
      cases o with
      | none => exact h_step_hyp_51818.trans h_eq_hyp_5226
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_eq_hyp_5226
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨h_step_hyp_57718.trans h_step_hyp_23630, le_rfl⟩
        | some l => exact ⟨(polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).2.trans h_step_hyp_23630, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (nn f false) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f false).2.1
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (nn f true) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f true).2.1
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (polynomialRingsDef_766 f) ≤ h_step_hyp_44584 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (hyg f).1
          · show h_step_hyp_44584 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_step_hyp_62558.trans h_le_hyp_380
        · refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 (gg f) ≤ km * J
          exact (hyg f).2.trans h_le_hyp_380
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 U ≤ km * J
          exact h_le_hyp_5316.trans h_le_hyp_380
        · refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 M ≤ logHeightFinrankDef_2 M / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
          · show logHeightFinrankDef_2 M / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]
            exact (h_step_hyp_33772.trans (mul_le_mul_of_nonneg_left h_le_hyp_12784 (Nat.cast_nonneg MatrixLinearNs1586))).trans h_le_hyp_380
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show logHeightFinrankDef_2 μ ≤ km * J
          exact h_step_hyp_31348.trans h_le_hyp_380
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show logHeightFinrankDef_2 (ww f s i) ≤ h_lt_hyp_1802 / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact ((h_step_hyp_41738 f s).2.2 i).2
          · show h_lt_hyp_1802 / J ≤ km
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_380
    · intro h0
      have h_deriv_hyp_28 : abelianHeightsDef_36 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_deriv_hyp_28, map_zero])
    · intro l
      show abelianHeightsDef_36 c' x den * w' l = abelianHeightsDef_36 c' x (num l)
      apply inj
      rw [map_mul, hden, abelian_heights_eq_of_mvpoly_poly_lem_82]
      exact hrel l
    · exact ⟨h_step_hyp_56928, (finrank_le_lem_330 polynomial_rings_eq_of_matrix_lem_166).trans (h_step_hyp_51818.trans h_sum_mem_hyp_92)⟩
  have h_le_hyp_14758 : 0 ≤ logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) := by
    have := h_step_hyp_46088 M
    have := (h_step_hyp_46088 _).trans (hyg linear_recurrence_eq_lem_96).1
    positivity
  have h_step_hyp_36638 : (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) + 1 / km) * J ≤
      logNorm (submoduleDef_176 (.inl (.inr (.inr 0)))) := by
    show _ ≤ logNorm U
    have expand : (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J) + 1 / km) * J =
        logHeightFinrankDef_2 M + (h_step_hyp_44584 + ((n * k : ℕ) : ℝ) * h_lt_hyp_1802) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have matrix_linear_eq_lem_1488 : δ * J ≤ infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_828]; linarith only [horder]
    have h_a : (MatrixLinearNs1586 : ℝ) * finrankLogDef_14 F ≤ MatrixLinearNs1586 * (IsCoreArithmeticExistsPred468 * J) := mul_le_mul_of_nonneg_left h_le_hyp_7156 (Nat.cast_nonneg MatrixLinearNs1586)
    have h_c : 4 * (MatrixLinearNs1586 : ℝ) * IsCoreArithmeticExistsPred468 * J ≤ δ * J := mul_le_mul_of_nonneg_right h_le_hyp_186 h_lt_hyp_1466.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_hyp_55174 h_lt_hyp_1466.le
    nlinarith only [hnorm, matrix_linear_eq_lem_1488, h_step_hyp_33772, h_a, h_c, h_e]
  have sumDef_588 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), km < p → IsUnit (s polynomial_rings_eq_of_matrix_lem_166) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ
        (logHeightFinrankDef_2 M / J + h_step_hyp_44584 / J + ((n * k : ℕ) : ℝ) * (h_lt_hyp_1802 / J)) e km := by
    intro p _ s hp hsN
    have hu : s polynomial_rings_eq_of_matrix_lem_166 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_hyp_278 := polynomial_rings_eq_of_mvpoly_poly_lem_948 hI polynomial_rings_eq_of_matrix_lem_166 absDef_186 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, infPlaceFinPlaceDiscrDef, h_step_hyp_48972, h_log_abs_mem_hyp, hQ⟩ := h_step_hyp_44314 p (by omega) _ h_exists_hyp_278
    have h_step_hyp_42952 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (absDef_186 g)) := fun g => by
      show s (absDef_186 g) = s polynomial_rings_eq_of_matrix_lem_166 * (↑hsN.unit⁻¹ * s (absDef_186 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ h_lt_hyp_1802 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_hyp_44584 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_lt_hyp_1802 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_step_hyp_42952 m Q A R h infPlaceFinPlaceDiscrDef h_step_hyp_48972 h_log_abs_mem_hyp hQ τ (h_lt_hyp_1802 / J) (h_step_hyp_44584 / J) (div_nonneg h_lt_hyp_468 h_lt_hyp_1466.le) hτ km hkk'
  have sumDef_264 := h_step_hyp_3164 F J _ c' submoduleDef_176 τ polynomial_rings_eq_of_matrix_lem_166 matrix_linear_exists_lem_288 h_le_hyp_14758 h_step_hyp_36638 sumDef_588
  exact abelian_heights_prop_lem_234 house _ mt h_step_hyp_4570 (fun l => convex_measure_eq_lem_4552 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (polynomial_rings_le_lem_1006 (.inl l) (Finset.mem_univ _)).1) sumDef_264

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
