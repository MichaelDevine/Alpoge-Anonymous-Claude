module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_fin_place_lem_64 {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem log_height_finrank_le_of_inf_place_lem_2 {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have matrix_linear_le_lem_796 : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (witt_subspace_le_of_fin_place_lem_64 hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [matrix_linear_le_lem_796, finprod_one]
  have h_mem_hyp_368 : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (core_arithmetic_eq_lem_15176 v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos h_mem_hyp_368

theorem WittSubspaceStruct244 {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → AbcStatement.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with h_step_hyp_616
  have hp : p ≠ 0 := by
    rw [h_step_hyp_616, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with h_step_hyp_7092
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with h_step_hyp_38540
  have hq : q.Monic := monic_integralNormalization hp
  set mvpoly_poly_tot_deg_eq_lem_16 : ℂ[X] := q.map (algebraMap ℤ ℂ) with h_step_hyp_21412
  have h_ne_zero_hyp_136 : mvpoly_poly_tot_deg_eq_lem_16 ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (mvpoly_poly_tot_deg_eq_lem_16.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with h_step_hyp_61354
  have polynomial_rings_eq_lem_3176 : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have h_step_hyp_7018 : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (mvpoly_poly_tot_deg_eq_lem_16.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) mvpoly_poly_tot_deg_eq_lem_16 = v.embedding (aeval y q) := by
      rw [h_step_hyp_21412, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : mvpoly_poly_tot_deg_eq_lem_16.IsRoot (v.embedding y) := by
      show eval _ mvpoly_poly_tot_deg_eq_lem_16 = 0
      rw [he, polynomial_rings_eq_lem_3176, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_ne_zero_hyp_136 witt_subspace_prop_of_mvpoly_poly_lem_138
    have hlt' : ‖v.embedding y‖ < (mvpoly_poly_tot_deg_eq_lem_16.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have h_step_hyp_60572 : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have h_step_hyp_56206 : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [h_step_hyp_61354, inv_mul_cancel_left₀ ha']
  have h1 := log_height_finrank_le_of_inf_place_lem_2 h_step_hyp_7018 (le_max_right _ _) hy
  have h2 := log_height_finrank_le_of_inf_place_lem_2 h_step_hyp_60572 (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [h_step_hyp_56206]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (mvpoly_poly_tot_deg_eq_lem_16.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10
