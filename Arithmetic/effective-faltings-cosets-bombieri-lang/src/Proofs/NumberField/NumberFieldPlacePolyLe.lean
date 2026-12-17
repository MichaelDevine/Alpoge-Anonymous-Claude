module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxNs6103.AuxNs155
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_5174 {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem finrank_log_le_of_place_lem_7 {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (aux_sym_6589 : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have aux_sym_3753 : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (aux_sym_5174 hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [aux_sym_3753, finprod_one]
  have h_step_4221 : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (aux_sym_6589 v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos h_step_4221

theorem number_field_aeval_eq_zero_of_poly_lem {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → aux_sym_4157.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with h_step_493
  have hp : p ≠ 0 := by
    rw [h_step_493, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with h_step_6211
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with h_step_34025
  have hq : q.Monic := monic_integralNormalization hp
  set aux_sym_5202 : ℂ[X] := q.map (algebraMap ℤ ℂ) with h_step_18924
  have h_step_4248 : aux_sym_5202 ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (aux_sym_5202.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with h_step_54288
  have aux_sym_4921 : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have h_step_6147 : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (aux_sym_5202.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) aux_sym_5202 = v.embedding (aeval y q) := by
      rw [h_step_18924, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have aux_sym_5102 : aux_sym_5202.IsRoot (v.embedding y) := by
      show eval _ aux_sym_5202 = 0
      rw [he, aux_sym_4921, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_step_4248 aux_sym_5102
    have hlt' : ‖v.embedding y‖ < (aux_sym_5202.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have h_step_53615 : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have h_step_49759 : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [h_step_54288, inv_mul_cancel_left₀ ha']
  have h1 := finrank_log_le_of_place_lem_7 h_step_6147 (le_max_right _ _) hy
  have h2 := finrank_log_le_of_place_lem_7 h_step_53615 (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [h_step_49759]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4157.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (aux_sym_5202.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end aux_sym_5167.V.AuxNs6103.AuxNs155
