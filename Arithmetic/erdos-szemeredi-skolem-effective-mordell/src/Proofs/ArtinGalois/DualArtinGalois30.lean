module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.AbelianHeights.ArtinGaloisNs2892CountAbelianHeightsEq
public import Proofs.PolynomialRings.ArtinGaloisNs2892IndependenceDerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace ArtinGaloisNs546
open NumberField IsDedekindDomain FractionalIdeal Neron Neron.ArtinGaloisNs2892

theorem artin_galois_prop_lem_30 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : LinearRecurrenceNs4 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem artin_galois_eq_lem_2908 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    sum_eq_lem_32 L (-φ) x = -sum_eq_lem_32 L φ x := by
  unfold sum_eq_lem_32
  exact neg_smul _ _

theorem artin_galois_exists_of_prime_spectrum_ideal_lem {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ placeOrder w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_le_hyp_7218 : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have coeff_ne_zero_of_val_lem : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI h_prod_ne_zero_hyp_6, count_self] at this
    omega
  obtain ⟨c, h_mem_hyp_3966, h_step_hyp_31886⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h_le_hyp_7218 coeff_ne_zero_of_val_lem)
  have hc0 : c ≠ 0 := fun h => h_step_hyp_31886 (h ▸ zero_mem _)
  refine ⟨c, h_mem_hyp_3966, hc0, not_lt.1 fun hlt => h_step_hyp_31886 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 h_mem_hyp_3966)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have h_ideal_ne_zero_hyp : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [matrix_eq_zero_lem_168]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have h_lt_hyp_1466 : J ≠ 0 := fun h => h_ideal_ne_zero_hyp (by rw [h]; simp)
  have h_card_hyp_132 : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = placeOrder w c - count L w I := by
    rw [matrix_eq_zero_lem_168, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), abelian_heights_eq_lem_1278 w hc0,
      count_inv]
    ring
  rw [count_coe L w h_lt_hyp_1466] at h_card_hyp_132
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd h_lt_hyp_1466 w.irreducible).1 (by omega)
  have mvpoly_poly_submodule_exists_lem_6 : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [matrix_eq_zero_lem_168, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, mvpoly_poly_submodule_exists_lem_6, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end ArtinGaloisNs546

open ArtinGaloisNs546 NumberField IsDedekindDomain FractionalIdeal Neron Neron.ArtinGaloisNs2892 in
public theorem artin_galois_eq_lem_2776 : IsCoreArithmeticEqPred750 := by
  intro h_step_hyp_48964 h_le_hyp_9956 val_fld_5846 h_eq_hyp_6392 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g φ x I hx hI0 h_step_hyp_19400 s
  classical
  obtain ⟨w, hw⟩ := (val_fld_5846 L a).2.1 s
  obtain ⟨O, h_step_hyp_53718, h_step_hyp_20158, h_exists_hyp_178⟩ := ideal_eq_lem_84 L K g (sum_eq_lem_32 L φ x) I hI0 h_step_hyp_19400 w
  obtain ⟨T, hT⟩ := polynomial_rings_eq_lem_6030 L K g w O x (artin_galois_prop_lem_30 hx) h_step_hyp_53718 h_step_hyp_20158
  have h_step_hyp_44922 : LinearRecurrenceNs4 L T := ((h_step_hyp_48964 L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, mvpolyPolyMatrixDef_154, h_step_hyp_31844, h_step_hyp_49218⟩ := h_eq_hyp_6392 L K F a ψ polynomial_rings_eq_lem_148 g s w O T hw hT h_step_hyp_44922
  obtain ⟨f₀, hf₀, -⟩ := ((h_step_hyp_48964 L K g T).2.2 h_step_hyp_44922).1 (sum_eq_lem_32 L φ x)
  have sumDef_264 : sum_eq_lem_32 ArtinGaloisStruct462 (ψ φ) (ψ ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 (ψ f₀) (ψ ∘ T) := by
    have h := (h_le_hyp_9956 L K ArtinGaloisStruct462 F a ψ g 2 ![φ, -f₀] ![x, T] polynomial_rings_eq_lem_148.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, artin_galois_eq_lem_2908, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [artin_galois_eq_lem_2908, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ artinGaloisDef_1520 s (ψ φ) (ψ ∘ x) := by
    unfold artinGaloisDef_1520
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨mvpolyPolyMatrixDef_154, ψ ∘ T, ψ f₀, h_step_hyp_31844, sumDef_264, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), polynomial_rings_eq_lem_148.1, RingHom.comp_apply, mvpolyPolyMatrixDef_154.const]
  obtain ⟨c₁, h_step_hyp_13538, h_ne_zero_hyp_634, hc₁⟩ := artin_galois_exists_of_prime_spectrum_ideal_lem w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have val_fld_4070 := ideal_norm_ideal_ne_zero_lem w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero h_ne_zero_hyp_634 (inv_ne_zero val_fld_4070)
    have hreg : RegularOn L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • sum_eq_lem_32 L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [sum_eq_lem_32]
    have h := h_exists_hyp_178 _ hc0 hreg
    rw [abelian_heights_eq_lem_956 w h_ne_zero_hyp_634 (inv_ne_zero val_fld_4070), abelian_heights_eq_lem_2658] at h
    have := ideal_norm_ideal_lt_lem w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := polynomial_rings_eq_lem_4674 L K w O h_step_hyp_53718 h_step_hyp_20158 f₀ hf
  have hreg : RegularOn L O (algebraMap L K e⁻¹ • sum_eq_lem_32 L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, sum_eq_lem_32, smul_smul]
  have hle := h_exists_hyp_178 e⁻¹ (inv_ne_zero he0) hreg
  rw [abelian_heights_eq_lem_2658] at hle
  refine ⟨c₁, h_step_hyp_13538, ?_⟩
  have h_ne_zero_hyp_552 : c₁ * e ≠ 0 := mul_ne_zero h_ne_zero_hyp_634 he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (h_step_hyp_20158 _).2 ((val_iff_lem_10 w (inv_ne_zero h_ne_zero_hyp_552)).2
    (by rw [abelian_heights_eq_lem_2658, abelian_heights_eq_lem_956 w h_ne_zero_hyp_634 he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 h_ne_zero_hyp_634
  have matrix_linear_eq_zero_lem_1192 : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have h_mem_hyp_1168 : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (h_step_hyp_49218 _).1 h_mem_hyp_1168
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * artinGaloisDef_1520 s (ψ φ) (ψ ∘ x) := by gcongr

end Arithmetic2.AbelianHeights.Dual
