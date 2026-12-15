import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.ArtinGalois.ArtinGaloisNs1708MvpolyPoly6

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open NumberField Module Height SmoothCurve SmoothCurve.AbelianHeightsStateNs SchemesCurvesNs522 ArtinGaloisNs1708
namespace ArtinGaloisNs1708

theorem core_arithmetic_prop_lem_28 {E K : Type} [Field E] [Field K] (σ : E →+* K) {n k : ℕ} {b : Fin n → E} {l a μ : E} {s : Set K}
    (hk : 0 < k) (hb : b ≠ 0) (hl : l ≠ 0) (H : ∀ j, ∃ G ∈ s, σ l * σ (b j) = G * σ a * σ μ ^ k) :
    μ ≠ 0 ∧ ∀ j, ∃ G, σ G ∈ s ∧ l * b j ^ 1 = G * a ^ 1 * μ ^ k := by
  simp only [mul_assoc, ← map_pow, ← map_mul, pow_one] at H ⊢
  have ne : a * μ ^ k ≠ 0 := fun z => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    obtain ⟨G, -, e⟩ := H j
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl hj e
  refine ⟨fun z => ne (by rw [z, zero_pow hk.ne', mul_zero]), fun j => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H j
  rwa [map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero σ).2 ne)]

end ArtinGaloisNs1708

theorem witt_subspace_eq_lem_1446 (_h : WittSubspaceStruct184) : MatrixLinearNs2012.IsLogHeightFinrankLogExistsPred4 := by
  classical
  intro K L _ _ _ _ _ _ F _ _ _ _ g m n n' k N x y τ T a b l hk ha hb hl H
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  refine ⟨insert l (T.image (fun Δ => x.ev (τ / Δ.u)) ∪ Finset.univ.image fun i => algebraMap F K (finBasis ℚ F i)),
    fun E _ _ σ hs => ?_⟩
  obtain ⟨ι, hι⟩ := artin_galois_eq_lem_7580 (algebraMap F K) σ fun i => hs (by simp)
  obtain ⟨l, rfl⟩ := hs (Finset.mem_insert_self _ _)
  have hl' : l ≠ 0 := (map_ne_zero σ).1 hl
  have key : ∀ β : ℕ+ → Set K, IsAbelianHeightsPropPred28 β → ∃ μ : E, (∃ Δ ∈ T, σ μ = x.ev (τ / Δ.u) ∧ Δ.ConvexMeasureNs78 g x y (β N)) ∧ μ ≠ 0 ∧
      ∃ i, ∀ j, ∃ G, σ G ∈ β N ∧ l * (ι ∘ b) j ^ 1 = G * (ι ∘ a) i ^ 1 * μ ^ k := fun β hβ => by
    obtain ⟨Δ, matrix_linear_ne_zero_lem_350, w, i, e⟩ := H β hβ
    obtain ⟨μ, hμ⟩ := hs (a := x.ev (τ / Δ.u))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ matrix_linear_ne_zero_lem_350)))
    have := core_arithmetic_prop_lem_28 σ (a := (ι ∘ a) i) (μ := μ) (s := β N) hk (WittSubspaceNs964.witt_subspace_ne_zero_lem_230 ι hb) hl'
      (by simpa only [Function.comp_apply, hι, hμ] using e)
    exact ⟨μ, ⟨Δ, matrix_linear_ne_zero_lem_350, hμ, w⟩, this.1, i, this.2⟩
  choose χ hχ using fun v : InfinitePlace E => WittSubspaceNs964.witt_subspace_eq_lem_804 σ v.embedding
  choose W hW using extend_2 σ
  choose μ hμ core_arithmetic_ne_zero_lem_264 hm using fun v => key _ ((core_arithmetic_eq_lem_13762.val_fld_5766 K).2.1 (χ v))
  choose μ' hμ' h_step_hyp_25714 hm' using fun v => key _ ((core_arithmetic_eq_lem_13762.val_fld_5766 K).1 (W v))
  have h_norm_hyp_34 : ∀ v a, ‖χ v (σ a)‖ = v a := fun v a => by rw [hχ, InfinitePlace.norm_embedding_eq]
  refine ⟨μ, μ', fun v => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, w⟩ := hμ v
    exact ⟨Δ, matrix_linear_ne_zero_lem_350, e, χ v, h_norm_hyp_34 v, w⟩
  · obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, w⟩ := hμ' v
    exact ⟨Δ, matrix_linear_ne_zero_lem_350, e, W v, hW v, w⟩
  have := core_arithmetic_eq_lem_13762.val_fld_5156 E _ _ 1 k N (ι ∘ b) (ι ∘ a) l μ μ' one_pos N.pos (WittSubspaceNs964.witt_subspace_ne_zero_lem_230 ι hb)
    (WittSubspaceNs964.witt_subspace_ne_zero_lem_230 ι ha) hl'
    (convex_measure_eq_lem_52 σ T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun v => ⟨core_arithmetic_ne_zero_lem_264 v, (hm v).imp fun i h j => (h j).imp fun G e => ⟨(h_norm_hyp_34 v G).ge.trans e.1, e.2⟩⟩)
    fun v => ⟨h_step_hyp_25714 v, (hm' v).imp fun i h j => (h j).imp fun G e => ⟨(hW v _).1 (by
      rw [map_mul, map_natCast]; exact e.1), e.2⟩⟩
  simp only [WittSubspaceNs964.mvpoly_poly_abs_eq_lem, Nat.cast_one, one_mul] at this
  have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
  have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have q : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have r : 0 ≤ finrank ℚ E * Real.log (N : ℕ) := mul_nonneg p.le (Real.log_natCast_nonneg _)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have e : (k : ℝ) * (finrank ℚ E * ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log (N : ℕ))) =
      finrank ℚ E * (logHeight a / finrank ℚ F) - finrank ℚ E * (logHeight b / finrank ℚ F) +
        k * (2 * (finrank ℚ E * Real.log (N : ℕ))) := by field_simp
  rw [e]
  nlinarith

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
