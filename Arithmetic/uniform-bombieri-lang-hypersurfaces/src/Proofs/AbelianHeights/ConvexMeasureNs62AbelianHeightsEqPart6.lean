module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.AbelianHeights.ConvexMeasureNs62LePrimeSpectrumPart2
import Proofs.AbelianHeights.ConvexMeasureNs62Le128
import Proofs.AbelianHeights.ConvexMeasureNs62LogPrimeSum

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem abelian_heights_eq_zero_of_prime_spectrum_prime_lem_2 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (core_arithmetic_eq_lem_23628 : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    valPrimeSpectrumDef_6 w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim core_arithmetic_eq_lem_23628 hm
  have := abelian_heights_eq_zero_of_prime_spectrum_prime_lem_6 hl hw h
  push_cast at this
  exact this

theorem abelian_heights_eq_zero_of_prime_spectrum_prime_lem_8 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (core_arithmetic_eq_lem_23628 : ¬ l ∣ 6 * p) :
    valPrimeSpectrumDef_6 w (6 * p : L) = 0 := by
  have := abelian_heights_eq_zero_of_prime_spectrum_prime_lem_6 hl hw core_arithmetic_eq_lem_23628
  push_cast at this
  exact this

theorem abelian_heights_prop_of_finrank_matrix_lem (hIM : PrimeSpectrumGaloisDiscrStruct) (h_le_hyp_8456 : PrimeSpectrumMatrixDetStruct4) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : IsArtinGaloisNeZeroPred4 W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ IsMatrixZmodMatrixEqZeroPred ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valPrimeSpectrumDef_6 w (6 * p * M a b : L) = 0 →
        0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (jInv W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.galois_finrank_exists_lem_2
  have coeff_ne_zero_of_val_lem : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := finrank_card_le_lem_30 (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := fin_place_eq_lem_22 (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have h_eq_hyp_7622 : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_le_hyp_966 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have val_fld_5594 : 0 ≤ C := by positivity
  have h_lt_hyp_998 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_eq_hyp_322 : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨h_poly_hyp_56, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, h_step_hyp_12898, h_log_le_hyp_124, h_step_hyp_59630⟩ := hP _ h_poly_hyp_56
      obtain ⟨s, a, hs, matrix_linear_mem_of_ideal_lem_42⟩ := hIM F L (r w) w coeff_ne_zero_of_val_lem hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => matrix_linear_mem_of_ideal_lem_42 h.symm
      obtain ⟨ψ, hψ, matrix_linear_mem_lem_1702⟩ := (hΨ a _ hab).2.2 w s
        (abelian_heights_eq_zero_of_prime_spectrum_prime_lem_2 hl hrw h_step_hyp_12898 (h_log_le_hyp_124 _ _ hab)) (abelian_heights_le_of_prime_spectrum_ideal_lem_2 a hrw h_step_hyp_59630) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, matrix_linear_mem_lem_1702⟩⟩
    · obtain ⟨a⟩ := coeff_ne_zero_of_val_lem
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using h_eq_hyp_322
  have h_step_hyp_26934 : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (valPrimeSpectrumDef_6 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨diff_det_eq_of_matrix_lem_6, h_step_hyp_35970⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine abelian_heights_prop_of_prime_spectrum_finrank_lem_4 h_le_hyp_8456 f hW hd hp hab diff_det_eq_of_matrix_lem_6 h_step_hyp_35970 _ r ?_
    intro w hw
    obtain ⟨h_mem_hyp_3222, h_le_hyp_5788⟩ := Finset.mem_filter.mp hw
    obtain ⟨h_poly_hyp_56, hrw⟩ := hT w h_mem_hyp_3222
    obtain ⟨hl, -, h_step_hyp_12898, -, h_step_hyp_59630⟩ := hP _ h_poly_hyp_56
    have hw' := hκ w h_mem_hyp_3222
    rw [h_le_hyp_5788] at hw'
    obtain ⟨-, -, s, hs, hsab, matrix_linear_mem_lem_1702⟩ := hw'
    exact ⟨hl, hrw, abelian_heights_eq_zero_of_prime_spectrum_prime_lem_8 hl hrw h_step_hyp_12898, abelian_heights_le_of_prime_spectrum_ideal_lem_2 _ hrw h_step_hyp_59630, s, hs, hsab, matrix_linear_mem_lem_1702⟩
  have h_eq_hyp_5888 : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun matrixLinearDef_184 => matrixLinearDef_184.1 ≠ matrixLinearDef_184.2)
    have hsub : T.image κ ⊆ U.biUnion (fun matrixLinearDef_184 => (Ψ matrixLinearDef_184.1 matrixLinearDef_184.2).image (fun ψ => (matrixLinearDef_184.1, matrixLinearDef_184.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun matrixLinearDef_184 hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact finrank_card_le_lem_4 (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have h_eq_hyp_1326 : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (valPrimeSpectrumDef_6 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ h_lt_hyp_998.ne']
  rw [h_eq_hyp_1326, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum h_step_hyp_26934
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h_eq_hyp_5888 val_fld_5594

end Corollaries.ConvexMeasureNs62
