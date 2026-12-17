import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs936
variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_115 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem le_of_place_lem_37 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem le_of_place_lem_124 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : aux_sym_2211 x ≤ Real.log C + Real.log K := by
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (le_of_place_lem_37 _ (by positivity) h))

theorem log_le_lem_210 (hμ : 2 ≤ finrankExpDef F) : Real.log (finrankExpDef F) ≤ numberFieldLogDef_15 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem eq_of_place_lem_25 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem le_of_place_lem_71 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end AuxNs936

open AuxNs936 in
theorem aux_lem_1810 (hR : numberFieldPlaceDef_8) (hC : numberFieldFinrankLogDef_63) : AuxNs936 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExpDef F := (hC F).2.1
  have aux_sym_5417 := log_le_lem_210 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := le_of_place_lem_124 (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((le_of_place_lem_115 _ w).trans (le_max_right _ _)) (by linarith))
    have e : aux_sym_2211 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExpDef F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (le_of_place_lem_115 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (le_of_place_lem_115 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have aux_sym_8200 := eq_of_place_lem_25 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at aux_sym_8200
      have hsub := le_of_place_lem_71 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [eq_of_place_lem_25] at hsub
      have hr := hc w
      have h_step_45916 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_step_22640 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_step_1004 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + finrankExpDef F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_step_45916]
      have aux_sym_4295 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExpDef F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have aux_sym_1112 : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have aux_sym_9946 : finrankExpDef F * w (β : F) ≤ finrankExpDef F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans aux_sym_1112) (by linarith)
      have aux_sym_3185 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := le_of_place_lem_124 (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : aux_sym_2211 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : aux_sym_2211 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have aux_sym_7858 : numberFieldLogDef_15 F = Real.log (3 * finrankExpDef F) := rfl
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
