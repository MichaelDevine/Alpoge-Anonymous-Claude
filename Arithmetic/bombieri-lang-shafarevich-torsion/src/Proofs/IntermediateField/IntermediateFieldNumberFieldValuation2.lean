module
public import Proofs.General.AuxLemmas259
public import Proofs.NumberField.NumberFieldIdealLocalizationEq
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace AuxNs1368
open NumberField IsDedekindDomain FractionalIdeal AuxNs4886 AuxNs4886.AuxNs6285

theorem aux_lem_519 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : AuxNs146 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem aux_eq_lem_4813 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    aux_sym_198 L (-φ) x = -aux_sym_198 L φ x := by
  unfold aux_sym_198
  exact neg_smul _ _

theorem ne_zero_of_number_field_lem_8 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ aux_sym_3788 w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_step_30850 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_step_25859 : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have aux_sym_8036 : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI h_step_30850, count_self] at this
    omega
  obtain ⟨c, h_step_51065, h_step_28119⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h_step_25859 aux_sym_8036)
  have hc0 : c ≠ 0 := fun h => h_step_28119 (h ▸ zero_mem _)
  refine ⟨c, h_step_51065, hc0, not_lt.1 fun hlt => h_step_28119 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 h_step_51065)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, aux_sym_5952⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have h_step_9750 : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [aux_sym_5952]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have h_step_35628 : J ≠ 0 := fun h => h_step_9750 (by rw [h]; simp)
  have h_step_40890 : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = aux_sym_3788 w c - count L w I := by
    rw [aux_sym_5952, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), aux_eq_lem_6574 w hc0,
      count_inv]
    ring
  rw [count_coe L w h_step_35628] at h_step_40890
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd h_step_35628 w.irreducible).1 (by omega)
  have aux_sym_2720 : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [aux_sym_5952, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, aux_sym_2720, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end AuxNs1368

open AuxNs1368 NumberField IsDedekindDomain FractionalIdeal AuxNs4886 AuxNs4886.AuxNs6285 in
public theorem aux_lem_9075 : auxDef_3561 := by
  intro h_step_43326 h_step_35481 aux_sym_9614 h_step_36880 L K F _ _ _ _ _ _ a ψ aux_sym_446 g φ x I hx hI0 h_step_17165 s
  classical
  obtain ⟨w, hw⟩ := (aux_sym_9614 L a).2.1 s
  obtain ⟨O, h_step_47543, h_step_17830, h_step_19212⟩ := aux_lem_5044 L K g (aux_sym_198 L φ x) I hI0 h_step_17165 w
  obtain ⟨T, hT⟩ := aux_lem_26967 L K g w O x (aux_lem_519 hx) h_step_47543 h_step_17830
  have h_step_39657 : AuxNs146 L T := ((h_step_43326 L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, aux_sym_10432, h_step_28090, h_step_43541⟩ := h_step_36880 L K F a ψ aux_sym_446 g s w O T hw hT h_step_39657
  obtain ⟨f₀, hf₀, -⟩ := ((h_step_43326 L K g T).2.2 h_step_39657).1 (aux_sym_198 L φ x)
  have aux_sym_4336 : aux_sym_198 aux_sym_7787 (ψ φ) (ψ ∘ x) = aux_sym_198 aux_sym_7787 (ψ f₀) (ψ ∘ T) := by
    have h := (h_step_35481 L K aux_sym_7787 F a ψ g 2 ![φ, -f₀] ![x, T] aux_sym_446.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, aux_eq_lem_4813, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [aux_eq_lem_4813, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ valuationEnnrealNnrealDef s (ψ φ) (ψ ∘ x) := by
    unfold valuationEnnrealNnrealDef
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨aux_sym_10432, ψ ∘ T, ψ f₀, h_step_28090, aux_sym_4336, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), aux_sym_446.1, RingHom.comp_apply, aux_sym_10432.const]
  obtain ⟨c₁, h_step_11943, h_step_18112, hc₁⟩ := ne_zero_of_number_field_lem_8 w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have aux_sym_6804 := ideal_ne_zero_lem w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero h_step_18112 (inv_ne_zero aux_sym_6804)
    have hreg : RegularOnInternal L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • aux_sym_198 L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [aux_sym_198]
    have h := h_step_19212 _ hc0 hreg
    rw [aux_eq_lem_4844 w h_step_18112 (inv_ne_zero aux_sym_6804), aux_eq_lem_13783] at h
    have := ideal_lt_lem_7 w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := aux_lem_21183 L K w O h_step_47543 h_step_17830 f₀ hf
  have hreg : RegularOnInternal L O (algebraMap L K e⁻¹ • aux_sym_198 L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, aux_sym_198, smul_smul]
  have hle := h_step_19212 e⁻¹ (inv_ne_zero he0) hreg
  rw [aux_eq_lem_13783] at hle
  refine ⟨c₁, h_step_11943, ?_⟩
  have h_step_15648 : c₁ * e ≠ 0 := mul_ne_zero h_step_18112 he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (h_step_17830 _).2 ((aux_iff_lem_41 w (inv_ne_zero h_step_15648)).2
    (by rw [aux_eq_lem_13783, aux_eq_lem_4844 w h_step_18112 he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 h_step_18112
  have aux_sym_7719 : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have h_step_14552 : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (h_step_43541 _).1 h_step_14552
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * valuationEnnrealNnrealDef s (ψ φ) (ψ ∘ x) := by gcongr

end aux_sym_5167.aux_sym_6953.Dual
