import Proofs.PolynomialRings.AllDegreesIdealNormIdeal
import Proofs.CoreArithmetic.AllDegreesMvpolyPolyCoeff
import Proofs.AbelianHeights.AbelianHeightsNs488LogHeightLe
import Proofs.ArtinGalois.IntegralPointsSumMem1014
import Proofs.PolynomialRings.IntegralPointsMvpolyPolyDeriv
import Proofs.AbelianHeights.AllDegreesFormFinrankLe206
import Proofs.ArtinGalois.PlaneModelArtinGaloisEqPart3

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial Module PlaneModel
open AllDegreesForm (finrankLogDef_14 finrank_le_lem_206)
open D.ConvexMeasureNs2232 (log_height_finrank_log_exists_lem)

theorem combinatorics_graph_le_lem_752 {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ polynomialRingsDef_192 (2 * δ * (14 * δ ^ 8)) N ^ g) :
    (30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2) ^ 18 * (B + 1) ≤ δ ^ (379 + 41 * g) := by
  have h1 : 30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2 ≤ δ ^ 21 :=
    calc _ ≤ 30 * (2 * δ * (14 * δ ^ 8)) * δ ^ 2 := by gcongr
      _ = 840 * δ ^ 11 := by ring
      _ ≤ δ ^ 10 * δ ^ 11 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 10))
      _ = _ := by ring
  have h2 : polynomialRingsDef_192 (2 * δ * (14 * δ ^ 8)) N ≤ δ ^ 41 :=
    calc _ ≤ 300 * (2 * δ * (14 * δ ^ 8)) ^ 2 * δ ^ 5 := by unfold polynomialRingsDef_192; gcongr
      _ = 235200 * δ ^ 23 := by ring
      _ ≤ δ ^ 18 * δ ^ 23 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 18))
      _ = _ := by ring
  have h3 : B + 1 ≤ δ * (δ ^ 41) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left h2 g)
    have : 1 ≤ (δ ^ 41) ^ g := Nat.one_le_pow _ _ (by positivity)
    have := Nat.mul_le_mul_right ((δ ^ 41) ^ g) hδ
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h1 18) h3).trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem combinatorics_graph_le_lem_2688 {g g' : ℕ} (h : 14 + g = g') : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ g)) ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem combinatorics_graph_le_lem_632 {c y U T h : ℝ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hU : 0 ≤ U) (hT : T ≤ y * (c * U + 2 * U))
    (hh : h ≤ c * (U + T)) : h ≤ 4 * (c * c * y) * U := by
  have matrix_linear_eq_lem_4104 : U ≤ c * U := le_mul_of_one_le_left hU hc
  have mvpoly_poly_eq_lem_1986 : c * U ≤ y * (c * U) := le_mul_of_one_le_left (by linarith) hy
  have polynomial_rings_eq_lem_4406 : T ≤ y * (3 * (c * U)) := hT.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have polynomial_rings_eq_lem_3516 := hh.trans (mul_le_mul_of_nonneg_left (show U + T ≤ 4 * (y * (c * U)) by linarith) (by linarith))
  linarith

open IntegralPoints.AbelianHeightsNs488 in
theorem tensor_liouville_le_lem_64 {x H f τ m β B κ l g T Y h Λ : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hf : 1 ≤ f) (hτ : f ≤ τ)
    (hm : 0 ≤ m) (hβ : 1 ≤ β) (hB : 0 ≤ B) (hb : β * (B + 1) ≤ x ^ e) (he : 2 + (5 * 200 + 5 * 200 + e) ≤ e')
    (hκ : κ ≤ x) (hl : l ≤ 2 * x ^ 4) (val_fld_2864 : 0 ≤ T) (h_eq_hyp_8132 : Λ = (x + 2) ^ 22 * (H + f))
    (hg : g ≤ (14 * x ^ 8 + x + 2) ^ 14 * ((x + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hY : Y ≤ (2 * x ^ 3 + 1) * ((2 * x ^ 3 + 1) * (Λ + 2 + 2 * x ^ 3 * T)) + 1) (hh : h ≤ Y + Λ + 3 + T + κ)
    (hT : T ≤ Λ + 1 ∨ T ≤ β * (B + 1) * (g + l + f + m) + B * τ) : h ≤ x ^ e' * (H + m + τ) := by
  have h1 : 1 ≤ x := le_trans one_le_two hx
  have h0 : 0 ≤ x := le_trans zero_le_one h1
  have h_lt_hyp_1960 : 0 ≤ H + f - 1 := by linarith only [hH, hf]
  have h4 : 4 ≤ x ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 2)
  have hX : 15 * x ≤ x ^ 5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 4)) h0
  have h_le_hyp_6862 : 0 ≤ Λ := by rw [h_eq_hyp_8132]; positivity
  have hΛ : Λ ≤ (x ^ 5) ^ 20 * (H + f - 1 + 1) := by
    rw [h_eq_hyp_8132, sub_add_cancel, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (show x + 2 ≤ x ^ 2 by nlinarith only [hx]) 22).trans ?_) (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hn3 : 2 * x ^ 3 + 1 ≤ (x ^ 5) ^ 3 := by
    have a1 := pow_le_pow_left₀ (by positivity) hX 3
    have a2 : 1 ≤ x ^ 3 := one_le_pow₀ h1
    rw [mul_pow] at a1
    linarith only [a1, a2]
  have hfin : 4 * ((x ^ 5) ^ 200 * (x ^ 5) ^ 200 * x ^ e) ≤ x ^ e' := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 he)
    rw [pow_add, pow_add, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hy : 1 ≤ x ^ e := one_le_pow₀ h1
  have hX1 : 1 ≤ x ^ 5 := one_le_pow₀ h1
  have hp := abelian_heights_le_lem_118 (κ := κ) (h := h) (by linarith only [hX, hx]) (by positivity) hn3 (by linarith only [hX, hκ, hx])
    val_fld_2864 h_lt_hyp_1960 h_le_hyp_6862 hΛ (by linarith only [hh, hY])
  have hS := abelian_heights_le_lem_132 hx hX h_lt_hyp_1960 h_le_hyp_6862 hΛ hg hl
  replace hΛ := hΛ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 20 ≤ 200 by norm_num))
    (by linarith only [h_lt_hyp_1960]))
  have hc : 1 ≤ (x ^ 5) ^ 200 := one_le_pow₀ hX1
  clear hg hY hn3 h_eq_hyp_8132 hl hX hX1 hh
  generalize (x ^ 5) ^ 200 = c at hp hS hΛ hc hfin
  generalize x ^ e = y at hb hy hfin
  have hU : 0 ≤ H + m + τ := by linarith
  have hcU : c * (1 + (H + f - 1)) ≤ c * (H + m + τ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_hyp_7068 : 0 ≤ c * (H + m + τ) := mul_nonneg (by linarith) hU
  refine (combinatorics_graph_le_lem_632 (T := T) hc hy hU ?_ (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))).trans
    (mul_le_mul_of_nonneg_right hfin hU)
  rcases hT with hT | hT
  · exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hy)
  · have mvpoly_poly_eq_lem_1986 : B ≤ y := le_trans (by nlinarith only [hβ, hB]) hb
    have polynomial_rings_eq_lem_4406 := (mul_le_mul_of_nonneg_left (show g + l + f + m ≤ c * (H + m + τ) + (H + m + τ) by linarith)
      (show 0 ≤ β * (B + 1) by positivity)).trans (mul_le_mul_of_nonneg_right hb (by linarith))
    have polynomial_rings_eq_lem_3516 := mul_le_mul mvpoly_poly_eq_lem_1986 (show τ ≤ H + m + τ by linarith) (by linarith) (by linarith)
    linarith

open IntegralPoints.AbelianHeightsNs488 in
theorem combinatorics_graph_eq_lem_4344 (hC : MvpolyPolyCoeffStruct10) (hSM : PolynomialRingsNs400) (hW : ZetaLSeriesNs) : Siegel := by
  intro δ g n K _ _ i G H S IsPolyCoeffNatDegLePred6 h_step_hyp_46168 hgn hH P hP hint j
  classical
  obtain ⟨hirr, Ω, _, _, x, y, hx, hxy, h_ne_zero_hyp_1506, h_step_hyp_43076, h_norm_mem_hyp_2⟩ := h_step_hyp_46168
  obtain ⟨M, C, κ, a₀, hκ, ha₀, h_step_hyp_22346, h_le_hyp_604, hgen, -, h_mem_hyp_2430⟩ := hSM δ K i G H Ω x y IsPolyCoeffNatDegLePred6 hH ⟨hirr, hx, hxy, h_ne_zero_hyp_1506⟩
  have h_ncard_abs_lt_hyp : {v : Place Ω | 1 < v.1 C.t}.encard = n := by
    rw [← h_norm_mem_hyp_2]
    refine congrArg _ (Set.ext fun v => ?_)
    have h_step_hyp_39124 : v.1 (κ : Ω) ≤ 1 := natCast_mem v.1.integer κ
    have hmul : v.1 y ≤ 1 → v.1 (κ * y) ≤ 1 := fun h => by rw [map_mul]; exact mul_le_one' h_step_hyp_39124 h
    simp only [Set.mem_setOf_eq, ← not_le, ← not_and_or, not_iff_not]
    refine ⟨fun h => ?_, fun h => h_le_hyp_604 ▸ v.1.map_sub_le h.1 (hmul h.2)⟩
    have h1 := val_le_of_prime_spectrum_fin_place_lem i v M.monic hgen.1 h
    rw [map_mul, v.2.2 _ ((map_ne_zero i).2 (by exact_mod_cast ha₀)), one_mul] at h1
    refine ⟨?_, h1⟩
    rw [show x = C.t + κ * y by rw [h_le_hyp_604]; ring]
    exact v.1.map_add_le h (hmul h1)
  obtain ⟨A, hAs, h_step_hyp_35612⟩ := (artin_galois_eq_lem_6078 artin_galois_eq_lem_6956 core_arithmetic_eq_lem_10388 (poly_exists_lem_20 core_arithmetic_eq_lem_10388) artin_galois_eq_lem_5300 mvpolyPolyMvpolyDef_170)
    K δ _ M i Ω C _ hgen
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  have h_ne_zero_hyp_1084 : M.Δ.map f ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).2 M.ne_zero
  have h_mem_hyp_2668 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ (M.Δ.map f).roots.toFinset := by
    intro v b e h_mem_hyp_1504 he
    have h0 := (artin_galois_eq_lem_5300 K δ _ M i Ω C _ v b e hgen h_mem_hyp_1504 he).1
    simp only [value_2, eval₂_C, coe_eval₂RingHom] at h0
    rw [Multiset.mem_toFinset, mem_roots h_ne_zero_hyp_1084, IsRoot.def, eval_map]
    exact h0
  have h_tot_deg_le_hyp_74 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
  have h_card_le_hyp_104 : (M.Δ.map f).roots.toFinset.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le (f := f)).trans h_tot_deg_le_hyp_74))
  obtain ⟨h_le_hyp_6498, l, hl, hnorm⟩ := PolynomialRingsNs1738 Ω C g n _ _ h_step_hyp_43076 h_ncard_abs_lt_hyp hgn h_step_hyp_35612 h_mem_hyp_2668
  have h_le_hyp_2556 : C.degree_2 ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_le_hyp_6498.trans h_le_hyp_2556
  have hl' : l ≤ 2 * δ ^ 4 := hl.trans ((Nat.mul_le_mul h_card_le_hyp_104 h_le_hyp_2556).trans_eq (by ring))
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', sumDef_264, h_step_hyp_47188, witt_subspace_prop_of_mvpoly_poly_lem_138, matrix_linear_exists_lem_288⟩ := artin_galois_eq_lem_1656 K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C _ A hgen hAs hnm h_step_hyp_35612.1
  obtain ⟨h_step_hyp_17138, h_irred_hyp_82, abelianHeightsDef_168, hat⟩ := polynomial_rings_eq_zero_lem_374 K i Ω C _ _ l G' (Nat.one_le_iff_ne_zero.2 (by positivity)) h_le_hyp_6498 sumDef_264
    h_step_hyp_35612.2.1 witt_subspace_prop_of_mvpoly_poly_lem_138 hnorm
  have h_coeff_eq_hyp_52 := coeff_sum_le_of_poly_nat_deg_lem M.monic M.sized.1 (h_mem_hyp_2430 P hP)
  have h_step_hyp_46074 := combinatorics_graph_le_of_mvpoly_poly_lem_10 ha₀ h_step_hyp_22346 κ P j
  have matrix_linear_exists_lem_288 := matrix_linear_exists_lem_288 _ _ (h_mem_hyp_2430 P hP)
  have ht₀ : ∀ v ∉ S, v.valuation K (P 0 - κ * P 1) ≤ 1 := fun v core_arithmetic_eq_lem_15176 => by
    refine (v.valuation K).map_sub_le (hint v core_arithmetic_eq_lem_15176 0) ?_
    rw [map_mul]
    exact mul_le_one' (natCast_mem (v.valuation K).integer κ) (hint v core_arithmetic_eq_lem_15176 1)
  obtain ⟨B, hB, h_eq_hyp_5490⟩ := hC (polynomialRingsDef_192 (2 * δ * (14 * δ ^ 8)) C.degree_2) (by
    have : 0 < (2 * δ * (14 * δ ^ 8)) ^ 2 * C.degree_2 ^ 5 := by positivity
    rw [polynomialRingsDef_192, mul_assoc]
    omega)
  have hfe : 1 ≤ finrankLogDef_14 K := finrank_le_lem_206
  have hft := finrank_log_le_lem_4 K
  have hT := fun s (hs : G'.eval₂ (MvPolynomial.eval ![1, P 0 - κ * P 1]) s = 0) =>
    hW _ _ l B K _ S s _ _ (mul_nonneg (Nat.cast_nonneg B) (by linarith)) (h_eq_hyp_5490 K) h_step_hyp_17138 h_irred_hyp_82
      ((hat _ _).symm.trans hs) ht₀
  have hb : ArtinGaloisStruct12 (2 * δ * (14 * δ ^ 8)) C.degree_2 1 ^ 18 * ((B : ℝ) + 1) ≤ (δ : ℝ) ^ (379 + 41 * 2 ^ 406) := by
    have := (Nat.cast_le (α := ℝ)).2 (combinatorics_graph_le_lem_752 hδ2 h_le_hyp_2556 hB)
    generalize 379 + 41 * 2 ^ 406 = e at this ⊢
    generalize 2 * δ * (14 * δ ^ 8) = a at this ⊢
    simpa [ArtinGaloisStruct12] using this
  have hb1 : 1 ≤ ArtinGaloisStruct12 (2 * δ * (14 * δ ^ 8)) C.degree_2 1 ^ 18 := one_le_pow₀ (by
    have : 1 ≤ 30 * (2 * δ * (14 * δ ^ 8)) * C.degree_2 ^ 2 * 1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold ArtinGaloisStruct12
    exact_mod_cast this)
  have he : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ 406)) ≤ 2 ^ 420 := combinatorics_graph_le_lem_2688 rfl
  clear hB
  generalize 379 + 41 * 2 ^ 406 = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  generalize ArtinGaloisStruct12 (2 * δ * (14 * δ ^ 8)) C.degree_2 1 ^ 18 = β at hb hb1 hT
  push_cast at h_step_hyp_47188 h_coeff_eq_hyp_52
  refine tensor_liouville_le_lem_64 (by exact_mod_cast hδ2) ((log_height_finrank_log_exists_lem _).trans (hH 0)) hfe hft
    (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hb1 (Nat.cast_nonneg B)
    hb he (Nat.cast_le.2 hκ) ?_ (log_height_finrank_log_exists_lem _) rfl (abelianHeightsDef_168.trans h_step_hyp_47188) h_coeff_eq_hyp_52 h_step_hyp_46074
    (matrix_linear_exists_lem_288.imp_right fun ⟨s, hs⟩ => hT s hs)
  exact (Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos l)).trans
    ((add_sub_cancel_right _ _).trans_le (by exact_mod_cast hl'))

end Arithmetic2.IntegralPoints.AllDegrees
