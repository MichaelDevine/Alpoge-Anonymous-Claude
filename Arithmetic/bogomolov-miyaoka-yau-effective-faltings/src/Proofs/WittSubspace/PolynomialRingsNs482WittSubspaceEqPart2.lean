import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1726PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs1876MvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs640IdealPrimeIff
import Proofs.WittSubspace.WittSubspaceMapNsMapTensorLiouvilleEq
import Proofs.WittSubspace.WittSubspaceNs1012InfPlaceFin

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus PolynomialRingsNs1726 ArtinGaloisNs1876 WittSubspaceNs1012











set_option maxHeartbeats 800000 in
theorem witt_subspace_eq_lem_3370 : IsCoreArithmeticEqPred878 := by
  intro schemes_curves_eq_lem_3492 schemes_curves_eq_of_inj_coeff_lem matrix_linear_eq_lem_10600 gb matrix_linear_eq_lem_7754 fs inf pointed δ r ε B hδ hε0 prop_fld_734 h_step_hyp_35220 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := matrix_linear_eq_lem_10600 δ (by omega)
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set diffOnDiffProdDef : G.support → F := fun m => G.coeff m with constantH
  have h_step_hyp_47188 : 0 ≤ Height.logHeight diffOnDiffProdDef := Height.logHeight_nonneg _
  have h_diff_hyp_84 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have h_abs_le_hyp_62 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (0 : ℝ) ≤ (small (genus δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus δ)) := by positivity
    positivity

  have h_eq_hyp_674 : value_2 Δ G ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_66 (by omega) hΔ G hG hs
  obtain ⟨X, ρ, h_step_hyp_47926, hpc, h_step_hyp_58940, h_step_hyp_19622⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have h_step_hyp_56966 : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => supp_coeff_exists_lem f G h_ne_zero_hyp_1506
  choose mF polynomial_rings_exists_lem_126 h_step_hyp_25370 using h_step_hyp_56966
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (polynomial_rings_exists_lem_126 f)
  have card_prod_le_lem_28 : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (h_step_hyp_25370 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => value_2 Δ (C (a w.1) * G) with h_step_hyp_8568
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [h_step_hyp_8568, polynomial_rings_eq_of_mvpoly_poly_lem_820 hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) h_eq_hyp_674
  have h_prod_le_hyp_10 : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    witt_subspace_le_of_mvpoly_poly_lem_18 w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact card_prod_le_lem_28 w.1 m
  set g := genus δ with hg
  have h_le_hyp_5208 : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with h_step_hyp_51464
  set CoreArithmeticNs2740 : Set (FinitePlace F) := {w | w (D w) < 1} with h_step_hyp_54950
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport h_le_hyp_5208
  have hS2 : CoreArithmeticNs2740.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport h_eq_hyp_674).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (value_2 Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have polynomial_rings_lt_lem_106 : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (polynomial_rings_exists_lem_126 w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (value_2 Δ (C (a w.1) * G)) = 1
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_820 hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (value_2 Δ G) = 1
      rw [polynomial_rings_lt_lem_106, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with h_step_hyp_43226
  have h_step_hyp_39100 : ∀ w ∉ S, GoodReduction g (lin_indep_eq_lem X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine h_step_hyp_58940 w (a w.1) (not_not.mp hw.1) (fun m => card_prod_le_lem_28 w.1 m) ?_
    exact le_antisymm (h_prod_le_hyp_10 w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_fin_place_log_eq_hyp_24, hsum⟩ := h_step_hyp_35220 F hF (lin_indep_eq_lem X) S hpc h_step_hyp_39100

  set φ : F →+* E := algebraMap F E with h_step_hyp_7710
  have hφ : Function.Injective φ := φ.injective
  set h_step_hyp_17430 : Fin 3 → E := φ ∘ x with h_step_hyp_53046
  have hxE : h_step_hyp_17430 ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set mvpolyPolyDef_420 : G.support → E := φ ∘ diffOnDiffProdDef with h_step_hyp_5716
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have h_le_hyp_1368 : mvpolyPolyDef_420 ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set IsCoreArithmeticExistsPred468 := ρ.coeff 0 with h_step_hyp_61498
  have h_lt_hyp_894 : IsCoreArithmeticExistsPred468 ≠ 0 := h_step_hyp_47926.2.2.2.1.ne_zero
  set coreArithmeticDef_2078 := map φ G with h_step_hyp_55172
  have hGE : coreArithmeticDef_2078.IsHomogeneous δ := hG.map φ
  have h_le_hyp_566 : IsSmoothForm coreArithmeticDef_2078 := witt_subspace_prop_lem_292 φ G hs
  have h_coeff_hyp_72 : ∀ m, coreArithmeticDef_2078.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have h_step_hyp_11730 : ∀ t : E, value_2 Δ (C t * coreArithmeticDef_2078) = t ^ N * φ (value_2 Δ G) := fun t => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_820 hΔ, h_step_hyp_55172, artin_galois_eq_of_mvpoly_poly_lem_134]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (h_step_hyp_17430 i)) with h_step_hyp_15620
  set matrixLinearDef_900 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (mvpolyPolyDef_420 m)) with hlg
  set discrLogAbsDef_6 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (value_2 Δ G))) with h_le_hyp_15032
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ IsCoreArithmeticExistsPred468)) with h_eq_hyp_6198
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * matrixLinearDef_900 f - discrLogAbsDef_6 f with hb
  have h_step_hyp_480 : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (h_step_hyp_17430 i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (h_step_hyp_17430 i)) (Set.finite_range _).bddAbove j)
  have h_le_hyp_6670 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have h_le_hyp_11796 : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have h_step_hyp_9024 : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (mvpolyPolyDef_420 m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (mvpolyPolyDef_420 m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + matrixLinearDef_900 v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_le_hyp_10960, hy1, matrix_linear_eq_lem_13028, h_step_hyp_4652, h_le_hyp_14420, hc, h_subset_hyp_160, hH, h_lt_hyp_1960, coeff_ne_zero_of_val_lem, heq⟩ :=
      h_step_hyp_19622 E v.1 ι (μ v) hι
    have h_ne_zero_hyp_558 : coreArithmeticDef_2078 ≠ 0 := fun h => h_ne_zero_hyp_1506 (map_injective φ hφ (by rw [← h_step_hyp_55172, h, map_zero]))
    obtain ⟨mv, h_cont_hyp_126, h_step_hyp_24104⟩ := supp_coeff_exists_lem v.1 coreArithmeticDef_2078 h_ne_zero_hyp_558
    have h_exp_le_hyp_16 : coreArithmeticDef_2078.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp h_cont_hyp_126
    have h_supp_mem_hyp_22 : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact h_exp_le_hyp_16 (by rw [h_coeff_hyp_72, h, map_zero])
    have supp_coeff_le_of_mvpoly_poly_lem_80 := WittSubspaceMapNs.witt_subspace_prop_of_mvpoly_poly_lem_174 hδ hΔ gb inf v coreArithmeticDef_2078 hGE h_le_hyp_566 (coreArithmeticDef_2078.coeff mv)⁻¹
      (inv_ne_zero h_exp_le_hyp_16) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (h_step_hyp_24104 m) (v.1.nonneg _))
      h_step_hyp_17430 hxE X' ρ' c y z n H H' hb' hy1 matrix_linear_eq_lem_13028 h_step_hyp_4652 h_le_hyp_14420 hc h_subset_hyp_160 hH h_lt_hyp_1960 coeff_ne_zero_of_val_lem heq
    rw [h_step_hyp_11730, map_mul, map_pow] at supp_coeff_le_of_mvpoly_poly_lem_80
    have hμ0 : μ v ≠ 0 := hι.1
    have h_ne_zero_hyp_1368 : 0 < v (coreArithmeticDef_2078.coeff mv) := v.pos_iff.mpr h_exp_le_hyp_16
    have hA : 0 < v (coreArithmeticDef_2078.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero h_exp_le_hyp_16)
    have hV : 0 < v (φ (value_2 Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr h_eq_hyp_674)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_le_hyp_10960]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr h_lt_hyp_894))
    have h_le_hyp_7330 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [h_le_hyp_10960, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr h_lt_hyp_894)).ne']
      rfl
    have hsup : (⨆ m, v.1 (mvpolyPolyDef_420 m)) = v (coreArithmeticDef_2078.coeff mv) := by
      rw [h_step_hyp_9024 v.1 mv h_supp_mem_hyp_22 fun m => by rw [← h_coeff_hyp_72, ← h_coeff_hyp_72]; exact h_step_hyp_24104 m, h_coeff_hyp_72]
      rfl
    have hlg : matrixLinearDef_900 v.1 = -Real.log (v (coreArithmeticDef_2078.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := abelian_heights_le_lem_230 (δ - 3) N (h_step_hyp_480 v.1) hP hA hV supp_coeff_le_of_mvpoly_poly_lem_80.2
    have h_log_le_hyp_136 := Real.log_le_log (by positivity) supp_coeff_le_of_mvpoly_poly_lem_80.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at h_log_le_hyp_136
    rw [h_le_hyp_6670] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_step_hyp_17430 i)) := rfl
    have e2 : discrLogAbsDef_6 v.1 = Real.log (v (φ (value_2 Δ G))) := rfl
    have matrix_linear_eq_lem_9940 : b v.1 = N * matrixLinearDef_900 v.1 - discrLogAbsDef_6 v.1 := rfl
    have matrix_linear_eq_lem_8308 : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have core_arithmetic_eq_lem_18972 : b v.1 = -(N * Real.log (v (coreArithmeticDef_2078.coeff mv)⁻¹)) - discrLogAbsDef_6 v.1 := by rw [matrix_linear_eq_lem_9940, hlg]; ring
    rw [e1, core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_8308, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ MatrixLinearNs110.InjSurjStruct E {w} := by
    intro v
    have : v ∈ MatrixLinearNs110.InjSurjStruct E (Set.univ : Set (FinitePlace F)) := by rw [(schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have matrix_linear_mem_lem_1702 := (schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + matrixLinearDef_900 v.1 with hq
  set polynomial_rings_eq_lem_4016 : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have h_step_hyp_31584 : ∀ w v, v ∈ MatrixLinearNs110.InjSurjStruct E {w} → polynomial_rings_eq_lem_4016 v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v core_arithmetic_eq_lem_15176
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_le_hyp_10960, hy1, matrix_linear_eq_lem_13028, h_step_hyp_4652, h_le_hyp_14420, hc, h_subset_hyp_160, hH, h_lt_hyp_1960, coeff_ne_zero_of_val_lem, heq⟩ :=
      h_step_hyp_19622 E v.1 ι (ν v) hι
    have supp_coeff_le_of_mvpoly_poly_lem_80 := WittSubspaceNs640.witt_subspace_prop_of_mvpoly_poly_lem_206 hδ hΔ schemes_curves_eq_of_inj_coeff_lem fs matrix_linear_eq_lem_7754 w v core_arithmetic_eq_lem_15176 G hG hs (a w.1) (card_prod_le_lem_28 w.1)
      h_step_hyp_17430 hxE X' ρ' c y z hb' hc h_subset_hyp_160 h_step_hyp_4652 h_le_hyp_14420
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have h_step_hyp_13546 : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((matrix_linear_mem_lem_1702 w v core_arithmetic_eq_lem_15176 (a w.1 * G.coeff m)).1).mpr (card_prod_le_lem_28 w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (mvpolyPolyDef_420 m)) = v (φ (G.coeff (mF w.1))) := h_step_hyp_9024 v.1 (mF w.1) (polynomial_rings_exists_lem_126 w.1) h_step_hyp_13546
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : matrixLinearDef_900 v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have h_lt_hyp_468 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (value_2 Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_eq_hyp_674)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_le_hyp_10960]; exact FinitePlace.pos_iff.mpr (mul_ne_zero h_lt_hyp_468 ((map_ne_zero φ).mpr h_lt_hyp_894))
    have h_le_hyp_7330 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [h_le_hyp_10960, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr h_lt_hyp_468).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_lt_hyp_894)).ne']
      rfl
    have h_step_hyp_43102 : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (value_2 Δ G)) := by
      change v (φ (value_2 Δ (C (a w.1) * G))) = _
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_820 hΔ, map_mul, map_pow, map_mul, map_pow]
    have h_log_hyp_220 : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (value_2 Δ G))) := by
      rw [h_step_hyp_43102, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := supp_coeff_le_of_mvpoly_poly_lem_80.1
    rw [show v (algebraMap F E (value_2 Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (value_2 Δ G)) from h_step_hyp_43102] at h1
    have hlb := abelian_heights_le_lem_230 (C := 1) (δ - 3) N (h_step_hyp_480 v.1) hP hA hV h1
    rw [h_le_hyp_6670, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_step_hyp_17430 i)) := rfl
    have e2 : discrLogAbsDef_6 v.1 = Real.log (v (φ (value_2 Δ G))) := rfl
    have matrix_linear_eq_lem_9940 : polynomial_rings_eq_lem_4016 v = N * matrixLinearDef_900 v.1 - discrLogAbsDef_6 v.1 := rfl
    have matrix_linear_eq_lem_662 : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + matrixLinearDef_900 v.1 := rfl
    refine ⟨by rw [matrix_linear_eq_lem_9940, h_log_hyp_220, hlg, e2]; ring, by rw [matrix_linear_eq_lem_662, h_log_hyp_220, e1, hlg]; linarith, fun det_eq_lem_132 => ?_⟩
    have h_eq_hyp_566 := log_eq_zero_lem_20 (δ - 3) (h_step_hyp_480 v.1) hP hA (supp_coeff_le_of_mvpoly_poly_lem_80.2 det_eq_lem_132)
    rw [h_le_hyp_6670] at h_eq_hyp_566
    rw [matrix_linear_eq_lem_662, e1, hlg]
    linarith

  have h_step_hyp_31890 : φ IsCoreArithmeticExistsPred468 ≠ 0 := (map_ne_zero φ).mpr h_lt_hyp_894
  have h_tot_deg_le_hyp_76 : φ (value_2 Δ G) ≠ 0 := (map_ne_zero φ).mpr h_eq_hyp_674
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := prime_supp_eq_lem h_step_hyp_17430 hxE
  have hsg : (Function.support fun v : FinitePlace E => matrixLinearDef_900 v.1).Finite := prime_supp_eq_lem mvpolyPolyDef_420 h_le_hyp_1368
  have h_sum_hyp_34 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    h_fin_place_log_eq_hyp_24.subset fun v core_arithmetic_eq_lem_15176 h1 => core_arithmetic_eq_lem_15176 (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have h_lt_hyp_96 : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_step_hyp_31890).subset fun v core_arithmetic_eq_lem_15176 h1 =>
      core_arithmetic_eq_lem_15176 (by change Real.log (v (φ IsCoreArithmeticExistsPred468)) = 0; rw [show v (φ IsCoreArithmeticExistsPred468) = 1 from h1, Real.log_one])
  have h_eq_hyp_5872 : (Function.support fun v : FinitePlace E => discrLogAbsDef_6 v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_tot_deg_le_hyp_76).subset fun v core_arithmetic_eq_lem_15176 h1 =>
      core_arithmetic_eq_lem_15176 (by change Real.log (v (φ (value_2 Δ G))) = 0; rw [show v (φ (value_2 Δ G)) = 1 from h1, Real.log_one])
  have h_fin_place_supp_eq_hyp_12 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have h_surj_hyp_10 : (Function.support fun v : FinitePlace E => (N : ℝ) * matrixLinearDef_900 v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have h_step_hyp_28532 := (h_fin_place_supp_eq_hyp_12.union h_sum_hyp_34).subset (Function.support_add _ _)
  have h_supp_eq_hyp_32 := (h_step_hyp_28532.union h_lt_hyp_96).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (h_supp_eq_hyp_32.union hsg).subset (Function.support_add _ _)
  have finrank_le_lem_260 : (Function.support polynomial_rings_eq_lem_4016).Finite := (h_surj_hyp_10.union h_eq_hyp_5872).subset (Function.support_sub _ _)
  have h_mem_hyp_926 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, matrixLinearDef_900 v.1 := by
    rw [mul_finsum, ← finsum_add_distrib h_fin_place_supp_eq_hyp_12 h_sum_hyp_34, ← finsum_add_distrib h_step_hyp_28532 h_lt_hyp_96, ← finsum_add_distrib h_supp_eq_hyp_32 hsg]
  have h_step_hyp_11026 : ∑ᶠ v, polynomial_rings_eq_lem_4016 v = N * ∑ᶠ v : FinitePlace E, matrixLinearDef_900 v.1 - ∑ᶠ v : FinitePlace E, discrLogAbsDef_6 v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib h_surj_hyp_10 h_eq_hyp_5872]
  have hacc := witt_subspace_prop_of_fin_place_log_lem schemes_curves_eq_of_inj_coeff_lem q polynomial_rings_eq_lem_4016 hsq finrank_le_lem_260 D hD h_prod_le_hyp_10 hS2 (fun w v core_arithmetic_eq_lem_15176 => (h_step_hyp_31584 w v core_arithmetic_eq_lem_15176).1)
    (fun w v core_arithmetic_eq_lem_15176 => (h_step_hyp_31584 w v core_arithmetic_eq_lem_15176).2.1) (fun w v core_arithmetic_eq_lem_15176 => (h_step_hyp_31584 w v core_arithmetic_eq_lem_15176).2.2) ε hε0
  set MatrixLinearNs1568 := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set PolynomialRingsNs1006 := ∑ v : InfinitePlace E, (v.mult : ℝ) * matrixLinearDef_900 v.1
  set IsAbelianHeightsExistsPred230 := ∑ v : InfinitePlace E, (v.mult : ℝ) * discrLogAbsDef_6 v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set h_inf_place_log_eq_hyp := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have h_step_hyp_3144 : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * PolynomialRingsNs1006 - IsAbelianHeightsExistsPred230 := by
    simp only [T, PolynomialRingsNs1006, IsAbelianHeightsExistsPred230, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have h_exp_hyp_56 : -(finrank ℚ E * L) ≤ T := by
    rw [← h_step_hyp_3144, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * MatrixLinearNs1568 + h_inf_place_log_eq_hyp + IR + PolynomialRingsNs1006 ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← h_step_hyp_3144, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight h_step_hyp_17430 = MatrixLinearNs1568 + ∑ᶠ v : FinitePlace E, lx v.1 := inf_place_sum_mem_of_fin_place_log_height_lem h_step_hyp_17430 hxE
  have h_eq_hyp_9086 : Height.logHeight mvpolyPolyDef_420 = PolynomialRingsNs1006 + ∑ᶠ v : FinitePlace E, matrixLinearDef_900 v.1 := inf_place_sum_mem_of_fin_place_log_height_lem mvpolyPolyDef_420 h_le_hyp_1368
  have h_eq_hyp_7056 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := inf_place_log_eq_zero_of_fin_place_lem_4 (φ IsCoreArithmeticExistsPred468) h_step_hyp_31890
  have h_nat_deg_hyp : IsAbelianHeightsExistsPred230 + ∑ᶠ v : FinitePlace E, discrLogAbsDef_6 v.1 = 0 := inf_place_log_eq_zero_of_fin_place_lem_4 (φ (value_2 Δ G)) h_tot_deg_le_hyp_76
  have hex : Height.logHeight h_step_hyp_17430 = finrank F E * Height.logHeight x := schemes_curves_eq_lem_3492 F E (Fin 3) x
  have h_eq_hyp_1312 : Height.logHeight mvpolyPolyDef_420 = finrank F E * Height.logHeight diffOnDiffProdDef := schemes_curves_eq_lem_3492 F E G.support diffOnDiffProdDef

  set h_step_hyp_41444 : ℝ := (finrank F E : ℝ) with h_step_hyp_6536
  set polynomial_rings_eq_lem_3844 : ℝ := (finrank ℚ F : ℝ) with h_eq_hyp_4166
  set IsConvexMeasureEqPred148 : ℝ := (finrank ℚ E : ℝ) with h_finrank_lt_hyp_2
  have h_step_hyp_31794 : IsConvexMeasureEqPred148 = polynomial_rings_eq_lem_3844 * h_step_hyp_41444 := by
    rw [h_finrank_lt_hyp_2, h_eq_hyp_4166, h_step_hyp_6536, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have h_lt_hyp_1606 : 0 < h_step_hyp_41444 := by rw [h_step_hyp_6536]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with h_step_hyp_35022
  set pS := primeSum ((S : Set (FinitePlace F))) with h_step_hyp_30064
  set h_eq_hyp_4638 := primeSum S1 with h_step_hyp_38834
  set h_fin_place_abs_lt_hyp_2 := primeSum {w : FinitePlace F | w (D w) < 1} with h_step_hyp_20740
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ CoreArithmeticNs2740 := Set.Finite.coe_toFinset _
  have hpS : pS ≤ h_eq_hyp_4638 + h_fin_place_abs_lt_hyp_2 := by
    have hU := witt_subspace_le_of_fin_place_lem_40 schemes_curves_eq_of_inj_coeff_lem hS1 hS2
    rw [h_step_hyp_30064, hSc]
    exact hU
  have h_log_le_hyp_212 : h_eq_hyp_4638 ≤ polynomial_rings_eq_lem_3844 * Real.log (small g) := fin_place_finrank_log_ne_lem (small g) (Nat.factorial_pos _)
  have h_sum_hyp_300 : ∑ᶠ v, polynomial_rings_eq_lem_4016 v = N * Height.logHeight mvpolyPolyDef_420 - T := by
    rw [h_step_hyp_11026, h_eq_hyp_9086, hT]; linear_combination (-1 : ℝ) * h_nat_deg_hyp
  rw [h_sum_hyp_300] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight h_step_hyp_17430 = ((δ : ℝ) - 3) * MatrixLinearNs1568 + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight h_step_hyp_17430 + Height.logHeight mvpolyPolyDef_420 ≤ T / 2 + IsConvexMeasureEqPred148 * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight mvpolyPolyDef_420 - T) - h_step_hyp_41444 * (1 + ε) * h_fin_place_abs_lt_hyp_2 + h_step_hyp_41444 * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, h_eq_hyp_7056, h_mem_hyp_926, h_eq_hyp_9086, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight diffOnDiffProdDef + polynomial_rings_eq_lem_3844 * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (polynomial_rings_eq_lem_3844 * Real.log (small g) + ld) + B with IsConvexMeasureExistsPred82
  have key : h_step_hyp_41444 * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight diffOnDiffProdDef) ≤ h_step_hyp_41444 * Z := by
    have PolynomialRingsNs244 := mul_le_mul_of_nonneg_left h_exp_hyp_56 (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have BinaryPolynomial := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ h_step_hyp_41444 * (1 + ε))
    have MatrixLinearNs1854 := mul_le_mul_of_nonneg_left h_log_le_hyp_212 (by positivity : (0 : ℝ) ≤ h_step_hyp_41444 * (1 + ε))
    rw [hex, h_eq_hyp_1312, h_step_hyp_31794] at hY
    rw [h_step_hyp_31794] at PolynomialRingsNs244
    rw [IsConvexMeasureExistsPred82]
    ring_nf at hY PolynomialRingsNs244 BinaryPolynomial MatrixLinearNs1854 ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight diffOnDiffProdDef ≤ Z := le_of_mul_le_mul_left key h_lt_hyp_1606

  have h_eq_hyp_7920 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h_le_hyp_14970 : polynomial_rings_eq_lem_3844 ≤ r := by rw [h_eq_hyp_4166]; exact_mod_cast hF
  rw [IsConvexMeasureExistsPred82, h_le_hyp_11796] at h1
  exact exp_le_lem_402 δ r hδ ε B hε0 prop_fld_734 (small g) h_eq_hyp_7920 _ _ ld polynomial_rings_eq_lem_3844 h_diff_hyp_84 (by positivity) h_le_hyp_14970 h1

end Arithmetic2.MilnorWood.PolynomialRingsNs482
