import Proofs.WittSubspace.FLogNormPart2
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPolyPart2

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70

namespace CombinatoricsGraphNs386
variable {F : Type} [Field F] [NumberField F]

theorem norm_le_lem_1184 (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem finrank_card_le_of_norm_lem (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem finrank_card_abs_ne_zero_lem : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem abs_ne_zero_lem_222 (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem norm_abs_eq_of_prod_lem (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem combinatorics_graph_le_lem_412 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine finrank_card_le_of_norm_lem _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (norm_le_lem_1184 _ φ) (norm_le_lem_1184 _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem combinatorics_graph_le_lem_2784 (x y : 𝓞 F) : logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine finrank_card_le_of_norm_lem _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_le_lem_1184 _ φ) (norm_le_lem_1184 _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc logHeightFinrankDef_2 (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 := by linarith

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold logHeightFinrankDef_2
  rw [this]

theorem finrank_le_lem_66 (x y : 𝓞 F) (hy : y ≠ 0) :
    logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y := by
  classical
  have h_le_hyp_7544 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := norm_abs_eq_of_prod_lem y
  have hN1 := abs_ne_zero_lem_222 y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have h_prod_mem_hyp_4 : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (norm_le_lem_1184 (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              finrank_card_abs_ne_zero_lem]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (norm_le_lem_1184 _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' h_prod_mem_hyp_4 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h_le_hyp_7544)) (finrank_card_le_of_norm_lem _ hB key)
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc logHeightFinrankDef_2 x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub core_arithmetic_eq_lem_3242,
            Nat.cast_one]
        rfl

theorem finrank_le_lem_188 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * logHeightFinrankDef_2 x := by
  have h1 := abs_ne_zero_lem_222 x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (finrank_le_lem_26 x)⟩
  unfold logNorm artinGaloisDef
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem combinatorics_graph_eq_lem_4814 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : logNorm (x * y) =
    logNorm x + logNorm y := by
  have h1 := abs_ne_zero_lem_222 x hx
  have h2 := abs_ne_zero_lem_222 y hy
  unfold logNorm
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem combinatorics_graph_eq_lem_2140 (n : ℤ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    finrank_card_le_of_norm_lem _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have coeff_ne_zero_of_val_lem : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, finrank_card_abs_ne_zero_lem]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := coeff_ne_zero_of_val_lem
  have IsSumExistsPred28 : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := norm_le_lem_1184 (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold logHeightFinrankDef_2 artinGaloisDef
  rw [le_antisymm hle' IsSumExistsPred28]

theorem finrank_log_abs_eq_lem_2 (n : ℤ) : logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold logNorm
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end CombinatoricsGraphNs386

theorem combinatorics_graph_eq_lem_1352 : IsMvpolyPolyLePred26 := by
  intro F _ _ x y
  exact ⟨CombinatoricsGraphNs386.combinatorics_graph_le_lem_412 x y, CombinatoricsGraphNs386.combinatorics_graph_le_lem_2784 x y, CombinatoricsGraphNs386.combinatorics_graph_eq_lem_1380 x,
      log_height_ne_zero_lem_4 x,
    fun hy => CombinatoricsGraphNs386.finrank_le_lem_66 x y hy, fun hx => CombinatoricsGraphNs386.finrank_le_lem_188 x hx,
    fun hx hy => CombinatoricsGraphNs386.combinatorics_graph_eq_lem_4814 x y hx hy,
    fun n => ⟨CombinatoricsGraphNs386.combinatorics_graph_eq_lem_2140 n, CombinatoricsGraphNs386.finrank_log_abs_eq_lem_2 n⟩⟩

end Arithmetic2.F
