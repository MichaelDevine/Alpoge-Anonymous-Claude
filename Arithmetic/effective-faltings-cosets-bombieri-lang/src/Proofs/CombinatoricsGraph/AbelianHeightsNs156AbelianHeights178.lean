module

public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942
public import Proofs.WittSubspace.CorollariesWittSubspaceEq
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open AbcStatement Arithmetic2.V.EffectiveForm

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem combinatorics_graph_eq_lem_966 : IsCoreArithmeticEqPred272 := by
  intro G G' hL mvpoly_poly_tot_deg_le_lem_206 h_card_hyp_132 g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.abelian_heights_le_lem_2 (hG.artin_galois_le_lem_3310 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.witt_subspace_le_lem_236 _)
  have h_norm_lt_hyp_22 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have h_card_le_hyp_212 : 16 * G (g + 4) ≤ G' g := hL.le (hG.tensor_liouville_le_lem_8 h_norm_lt_hyp_22 hB) (by norm_num)
  have h_eq_hyp_9244 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have h_eq_hyp_7476 := witt_subspace_eq_lem_2014 F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans h_card_le_hyp_212
    exact (hph i).trans this
  push Not at hz
  have h_norm_lt_hyp_2 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have h_eq_hyp_4402 : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have h_card_le_hyp_136 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have h_step_hyp_43992 := mvpoly_poly_tot_deg_le_lem_206 (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans h_eq_hyp_9244)
    (by simpa [h_eq_hyp_7476] using fun i => (hph i).trans h_eq_hyp_9244) z h_norm_lt_hyp_2 (τ z) h_eq_hyp_4402
  rcases h_step_hyp_43992 with hex | h_step_hyp_43992
  · exact Or.inl (abelian_heights_prop_lem_178 hex (by omega))
  right
  have h_sum_hyp_304 := h_card_hyp_132 (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans h_eq_hyp_9244) (fun i => by rw [h_eq_hyp_7476]; exact (hph i).trans h_eq_hyp_9244) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, h_eq_hyp_7476] at h_sum_hyp_304
  rw [hcard, h_card_le_hyp_136, h_eq_hyp_7476] at h_step_hyp_43992
  have hdiff : ∑ i, AbcStatement.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (Corollaries.abelian_heights_le_lem_870 z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have h_le_hyp_15370 : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := Corollaries.log_height_le_lem_88 z
  have h_matrix_eq_hyp_6 : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right h_le_hyp_15370 hh
  have h_discr_finrank_eq_hyp_2 : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast h_card_le_hyp_212
  have diff_on_diff_exists_lem_8 := Real.log_two_lt_d9
  push_cast at h_step_hyp_43992 h_sum_hyp_304 hfin
  linarith

end Corollaries.AbelianHeightsNs156
