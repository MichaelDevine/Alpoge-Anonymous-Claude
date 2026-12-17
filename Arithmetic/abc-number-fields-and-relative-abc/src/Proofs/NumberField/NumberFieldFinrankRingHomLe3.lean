import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldMvpolyFinrank131

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349

namespace NumberFieldFinrankNs4
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_10707 (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem aux_decl_267 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem alg_hom_eq_lem_137 : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem aux_le_lem_6866 (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem alg_hom_complex_eq_lem_13 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem aux_lem_4545 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine aux_decl_267 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (aux_sym_10707 _ φ) (aux_sym_10707 _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem aux_le_lem_9496 (x y : 𝓞 F) : aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine aux_decl_267 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (aux_sym_10707 _ φ) (aux_sym_10707 _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (aux_sym_2211 x) (aux_sym_2211 y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc aux_sym_2211 (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := by linarith

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_2211 (-x) = aux_sym_2211 x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold aux_sym_2211
  rw [this]

theorem finrank_le_lem_17 (x y : 𝓞 F) (hy : y ≠ 0) :
    aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y := by
  classical
  have h_step_26990 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := alg_hom_complex_eq_lem_13 y
  have hN1 := aux_le_lem_6866 y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have h_step_12352 : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (aux_sym_10707 (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              alg_hom_eq_lem_137]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (aux_sym_10707 _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' h_step_12352 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h_step_26990)) (aux_decl_267 _ hB key)
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc aux_sym_2211 x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub aux_sym_1538,
            Nat.cast_one]
        rfl

theorem finrank_le_lem_53 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ finrank ℚ F * aux_sym_2211 x := by
  have h1 := aux_le_lem_6866 x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (finrank_norm_le_lem x)⟩
  unfold aux_sym_4393 aux_sym_17
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem aux_lem_25622 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_4393 (x * y) =
    aux_sym_4393 x + aux_sym_4393 y := by
  have h1 := aux_le_lem_6866 x hx
  have h2 := aux_le_lem_6866 y hy
  unfold aux_sym_4393
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem aux_sym_3995 (n : ℤ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    aux_decl_267 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have aux_sym_8036 : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, alg_hom_eq_lem_137]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := aux_sym_8036
  have aux_sym_1561 : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := aux_sym_10707 (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold aux_sym_2211 aux_sym_17
  rw [le_antisymm hle' aux_sym_1561]

theorem finrank_log_eq_lem_5 (n : ℤ) : aux_sym_4393 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold aux_sym_4393
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end NumberFieldFinrankNs4

theorem aux_lem_7820 : auxDef_4380 := by
  intro F _ _ x y
  exact ⟨NumberFieldFinrankNs4.aux_lem_4545 x y, NumberFieldFinrankNs4.aux_le_lem_9496 x y, NumberFieldFinrankNs4.aux_eq_lem_4033 x,
      aux_le_lem_8466 x,
    fun hy => NumberFieldFinrankNs4.finrank_le_lem_17 x y hy, fun hx => NumberFieldFinrankNs4.finrank_le_lem_53 x hx,
    fun hx hy => NumberFieldFinrankNs4.aux_lem_25622 x y hx hy,
    fun n => ⟨NumberFieldFinrankNs4.aux_sym_3995 n, NumberFieldFinrankNs4.finrank_log_eq_lem_5 n⟩⟩

end aux_sym_5167.F
