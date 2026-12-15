import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs146
variable {F : Type} [Field F] [NumberField F]

theorem inf_place_le_lem_24 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem inf_place_log_le_lem (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : logHeightFinrankDef_2 x ≤ Real.log C + Real.log K := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (inf_place_log_le_lem _ (by positivity) h))

theorem inf_place_log_le_lem_2 (hμ : 2 ≤ finrankExpDef_4 F) : Real.log (finrankExpDef_4 F) ≤ logDef_42 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem inf_place_le_lem_4 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem inf_place_sum_le_lem (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end WittSubspaceNs146

open WittSubspaceNs146 in
theorem witt_subspace_eq_lem_158 (hR : InfPlaceStruct2) (hC : FinrankLogStruct8) : WittSubspaceNs146 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExpDef_4 F := (hC F).2.1
  have diff_on_diff_exists_lem_8 := inf_place_log_le_lem_2 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := log_le_of_inf_place_lem_30 (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((inf_place_le_lem_24 _ w).trans (le_max_right _ _)) (by linarith))
    have e : logHeightFinrankDef_2 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExpDef_4 F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (inf_place_le_lem_24 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (inf_place_le_lem_24 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have mvpoly_poly_tot_deg_le_lem_206 := inf_place_le_lem_4 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at mvpoly_poly_tot_deg_le_lem_206
      have hsub := inf_place_sum_le_lem w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [inf_place_le_lem_4] at hsub
      have hr := hc w
      have h_ne_zero_hyp_1696 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_lt_hyp_894 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_ne_zero_hyp_34 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + finrankExpDef_4 F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_ne_zero_hyp_1696]
      have core_arithmetic_eq_of_matrix_lem_356 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExpDef_4 F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have log_sum_prod_exists_lem : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have abelian_heights_eq_lem_2914 : finrankExpDef_4 F * w (β : F) ≤ finrankExpDef_4 F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans log_sum_prod_exists_lem) (by linarith)
      have val_fld_1812 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := log_le_of_inf_place_lem_30 (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : logHeightFinrankDef_2 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : logHeightFinrankDef_2 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have matrix_linear_eq_lem_9940 : logDef_42 F = Real.log (3 * finrankExpDef_4 F) := rfl
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
