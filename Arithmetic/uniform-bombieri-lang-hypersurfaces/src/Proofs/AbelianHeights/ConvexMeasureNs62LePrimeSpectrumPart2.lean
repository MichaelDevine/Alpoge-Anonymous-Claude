module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.AbelianHeights.ConvexMeasureNs62IdealPrimeSpectrum
import Proofs.AbelianHeights.ConvexMeasureNs62HelpersZmod226
import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart7
import Proofs.ArtinGalois.ConvexMeasureNs62FinrankLePrime
import Proofs.AbelianHeights.ConvexMeasureNs62Le128
import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma val_le_of_prime_spectrum_lem_44 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ valPrimeSpectrumDef_6 w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold valPrimeSpectrumDef_6 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma abelian_heights_lt_of_prime_spectrum_val_lem {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < valPrimeSpectrumDef_6 w x := by
  have core_arithmetic_eq_lem_15176 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp core_arithmetic_eq_lem_15176).2 (by simpa using h)
  unfold valPrimeSpectrumDef_6
  omega

private lemma abelian_heights_eq_lem_10 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma abelian_heights_le_of_prime_spectrum_finrank_lem {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < valPrimeSpectrumDef_6 w y) :
    (valPrimeSpectrumDef_6 w (l : L) : ℝ) / d ^ 2 ≤ valPrimeSpectrumDef_6 w y := by
  have h1 : (valPrimeSpectrumDef_6 w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * valPrimeSpectrumDef_6 w y := by
    exact_mod_cast finrank_le_of_prime_spectrum_prime_lem E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < valPrimeSpectrumDef_6 w y := by exact_mod_cast hpos
  have has_deriv_eq_lem_62 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ has_deriv_eq_lem_62]
  nlinarith
theorem abelian_heights_prop_of_prime_spectrum_finrank_lem_4 (h_le_hyp_8456 : PrimeSpectrumMatrixDetStruct4) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : IsArtinGaloisNeZeroPred4 W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_measurable_hyp_84 : IsMatrixZmodMatrixEqZeroPred ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (IsConvexMeasureExistsPred82 : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧
      0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (valPrimeSpectrumDef_6 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, abs_eq_lem_1044, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have core_arithmetic_exists_lem_828 : 0 < d := hF.trans_le hd
  have h_diff_hyp_104 : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := abelian_heights_ne_zero_lem_318 hΔ abs_eq_lem_1044
  have h_eq_hyp_5364 := abelian_heights_ne_lem_38 hΔ abs_eq_lem_1044
  have h_ne_zero_hyp_1586 : a (jInv W) ≠ 0 := (map_ne_zero a).2 hj0
  have h_step_hyp_2626 : a (jInv W) ≠ 1728 := by
    intro h
    apply h_eq_hyp_5364
    apply a.injective
    rw [h, map_ofNat]
  have h_step_hyp_58688 : b (jInv W) ≠ 0 := (map_ne_zero b).2 hj0
  have h_step_hyp_38440 : b (jInv W) ≠ 1728 := by
    intro h
    apply h_eq_hyp_5364
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (jInv W) ≠ b (jInv W) := fun h => hab (abelian_heights_eq_lem_10 hadj h)
  have hG := h_le_hyp_8456 L f.ι p ![f.τ a, f.τ b] ![a (jInv W), b (jInv W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (valPrimeSpectrumDef_6 w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ h_measurable_hyp_84 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, h_ne_zero_hyp_1586, h_step_hyp_2626, f.prop_fld_1828 a⟩
    · exact ⟨f.invariant b, h_step_hyp_58688, h_step_hyp_38440, f.prop_fld_1828 b⟩
  · intro w hw
    obtain ⟨hr, hrv, core_arithmetic_eq_lem_23628, h_step_hyp_29518, s, hs, hcomp, matrix_linear_mem_lem_1702⟩ := IsConvexMeasureExistsPred82 w hw
    obtain ⟨E, h_mem_hyp_4078, h_eq_hyp_6258, hE⟩ := finrank_le_lem_148 a b (jInv W)
    have h_tot_deg_le_hyp_34 : finrank ℚ E ≤ d ^ 2 := hE.trans h_diff_hyp_104
    have hbs : b (jInv W) = s (a (jInv W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (jInv W)) ≤ 1 := val_le_of_prime_spectrum_lem_44 h_step_hyp_29518
    have hpos : 0 < valPrimeSpectrumDef_6 w (a (jInv W) - b (jInv W)) := by
      refine abelian_heights_lt_of_prime_spectrum_val_lem (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨core_arithmetic_eq_lem_23628, h_step_hyp_29518, ?_, ?_, ?_, ⟨f.S s a, ?_, matrix_linear_mem_lem_1702, ?_⟩⟩
    · have := abelian_heights_lt_of_prime_spectrum_val_lem_10 (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < valPrimeSpectrumDef_6 w (r w : L) := by exact_mod_cast this
      positivity
    · exact abelian_heights_le_of_prime_spectrum_finrank_lem E hr h_tot_deg_le_hyp_34 core_arithmetic_exists_lem_828 (sub_mem h_mem_hyp_4078 h_eq_hyp_6258) hpos
    · intro c hc hcpos
      have h_step_hyp_39136 : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact abelian_heights_le_of_prime_spectrum_finrank_lem E hr h_tot_deg_le_hyp_34 core_arithmetic_exists_lem_828 (sub_mem h_mem_hyp_4078 h_step_hyp_39136) hcpos
    · exact abelian_heights_eq_of_prime_spectrum_prime_lem f.root core_arithmetic_eq_lem_23628 hs (f.det s a)
    · intro k v core_arithmetic_eq_lem_15176
      have hact := f.core_arithmetic_eq_lem_24108 s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (val_le_of_prime_spectrum_prime_lem_6 f.ι f.root core_arithmetic_eq_lem_23628 (f.invariant a) h_step_hyp_29518 core_arithmetic_eq_lem_15176
        (f.prop_fld_1828 a k v))
  have core_arithmetic_prop_lem_2528 : ht (a (jInv W)) = ht (jInv W) := by
    let := a.toAlgebra
    exact witt_subspace_eq_lem_1570 (jInv W)
  have val_prod_le_lem_4 : ht (b (jInv W)) = ht (jInv W) := by
    let := b.toAlgebra
    exact witt_subspace_eq_lem_1570 (jInv W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, core_arithmetic_prop_lem_2528, val_prod_le_lem_4] at hG
  set h_ideal_norm_ideal_mem_hyp_2 := ∑ w ∈ Z, (valPrimeSpectrumDef_6 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with h_step_hyp_16364
  have hsum : ∑ w ∈ Z, (valPrimeSpectrumDef_6 w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      h_ideal_norm_ideal_mem_hyp_2 / d ^ 2 := by
    rw [h_step_hyp_16364, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : h_ideal_norm_ideal_mem_hyp_2 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (h_ideal_norm_ideal_mem_hyp_2 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (jInv W) + ht (jInv W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end Corollaries.ConvexMeasureNs62
