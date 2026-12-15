module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.ArtinGalois.DualCoeffEqZero

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal

namespace AbelianHeightsNs534

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_28 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
  {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ}

theorem coeff_eq_lem_342 (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ) (m : AbelianHeightsNs168 L K g)
    (σ : ArtinGaloisStruct462 →+* ℂ) : m.IsCoeffNormSumEqPred (σ.comp a) = IsCoeffEqPred6 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis coeff_ne_zero_of_val_lem σ).symm

theorem coeff_eq_lem_936 (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ) (m : AbelianHeightsNs168 L K g)
    (hm : m.Regular2) : LinearRecurrenceNs (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr coeff_ne_zero_of_val_lem, fun σ => ?_⟩
  rw [← coeff_eq_lem_342 hL hB hψ m σ]
  exact hm _

end AbelianHeightsNs534

open AbelianHeightsNs534 in
public theorem abelian_heights_eq_lem_2388 : IsCoreArithmeticLePred442 := by
  intro h_ne_zero_hyp_354 h_le_hyp_11758 hAB val_fld_5846 val_fld_4704 h_step_hyp_45124 h_le_hyp_88 h_mem_hyp_3310 hN h_step_hyp_57186 R C C₀ C₃ M₂ C₂ IsConvexMeasureExistsPred82 hR hT hS0 hC
  intro n K _ A S h_step_hyp_58940 m hm
  have hX := ideal_norm_ideal_le_of_prime_spectrum_lem_28 K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine CoreArithmeticNs152.artin_galois_prop_lem_1048 (hS0 n K A ((h_step_hyp_57186 K A).1 h0).1 S h_step_hyp_58940 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, h_step_hyp_34084⟩ := IsConvexMeasureExistsPred82 n K A
  obtain ⟨h_step_hyp_14068, h_step_hyp_58844, h_step_hyp_16080⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_7972, h_eq_hyp_8586, h_step_hyp_21980, hc, hloc, h_mem_hyp_368⟩ :=
    hN A.dim μ (R A.dim n) h_step_hyp_14068 K A (algebraMap K ArtinGaloisStruct462) τ u W T hg hμ h_step_hyp_58844 hτ hW hu hzar
  have hreg := coeff_eq_lem_936 h_le_hyp_11758 hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (mvpoly_poly_submodule_exists_lem_6.2.2 _ _).1 hreg
  have h_step_hyp_61496 : ∀ σ : ArtinGaloisStruct462 →+* ℂ, IsCoeffEqPred6 σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ₀ x₀ := fun σ => (mvpoly_poly_submodule_exists_lem_6.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have h_ne_zero_hyp_634 : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap ArtinGaloisStruct462 ℂ)).1
    rw [h_step_hyp_61496] at this
    simp at this
  have h_step_hyp_59356 : ∀ s : ArtinGaloisDefsNs6, artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * artinGaloisDef_1520 s φ₀ x₀ := by
    intro s
    rw [← (h_ne_zero_hyp_354 F F s A.dim φ₀ x₀).1 c₁ h_ne_zero_hyp_634]
    unfold artinGaloisDef_1520
    rw [hc₁]
  have h_step_hyp_6248 : IsAbelianHeightsExistsPred228 m :=
    h_le_hyp_88 K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ A.dim m (val_fld_4704.1 F F (AlgHom.id ArtinGaloisStruct462 F) A.dim φ₀ x₀ _ _ c₁ mvpoly_poly_submodule_exists_lem_6.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', h_step_hyp_2004, hζ, hrel, hcone, hψ', hS, -⟩ :=
    h_mem_hyp_3310 (8 * A.dim) (R A.dim n) h_step_hyp_14068 W h_step_hyp_58844 hW Ψ x' h_step_hyp_7972 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', h_step_hyp_59054⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' h_eq_hyp_6694 using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext h_eq_hyp_6694
  have h_step_hyp_12610 : LinearRecurrenceNs4 L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact h_eq_hyp_8586.1)
  have h_ne_zero_hyp_344 : φ₁' ≠ 0 := by
    rintro rfl
    exact h_eq_hyp_8586.2.1 (by rw [← h_step_hyp_59054, map_zero])
  obtain ⟨⟨m', h_step_hyp_8158, h_step_hyp_12216⟩, -⟩ := (h_le_hyp_11758 L _ (8 * A.dim)).2 φ₁' x₁' h_step_hyp_12610 h_ne_zero_hyp_344
  have h_coeff_eq_hyp_18 : ψ' m'.coeff = φ₁ := by rw [h_step_hyp_8158, h_step_hyp_59054]
  have h_eq_hyp_8326 : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [h_step_hyp_12216, h_eq_hyp_6694]
  have h_step_hyp_36942 : m'.Regular2 := by
    intro s
    obtain ⟨σ, rfl⟩ := (val_fld_5846 L a').2.2.1 s
    rw [coeff_eq_lem_342 h_le_hyp_11758 hAB hψ' m' σ, h_coeff_eq_hyp_18, h_eq_hyp_8326]
    exact h_eq_hyp_8586.2.2 σ
  have h_step_hyp_56216 : IsAbelianHeightsExistsPred228 m' := h_le_hyp_88 L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [h_coeff_eq_hyp_18, h_eq_hyp_8326]; exact h_step_hyp_21980)
  have finrank_le_lem_260 := (hT (8 * A.dim)).2 (R A.dim n) h_step_hyp_14068 h_step_hyp_16080 W hW.1 L ((algebraMap ArtinGaloisStruct462 ℂ).comp a') y h_step_hyp_2004 hζ hrel F' ρ
    hcone m' h_step_hyp_36942 h_step_hyp_56216
  have h_eq_hyp_2604 := CoreArithmeticNs152.artin_galois_prop_lem_1048 finrank_le_lem_260 (add_le_add (h_step_hyp_34084 S h_step_hyp_58940 L _ y h_step_hyp_2004) le_rfl)
  have hcmp := h_step_hyp_45124 K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ h_ne_zero_hyp_634)) hm h_step_hyp_36942 h_step_hyp_6248 (fun s => by
      rw [h_coeff_eq_hyp_18, h_eq_hyp_8326, h_step_hyp_59356 s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [coeff_eq_lem_342 h_le_hyp_11758 hAB hψ m σ, coeff_eq_lem_342 h_le_hyp_11758 hAB hψ' m' σ, h_coeff_eq_hyp_18, h_eq_hyp_8326, h_step_hyp_61496 σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * IsCoeffEqPred6 σ φ₀ x₀ ^ 8 := by gcongr; exact h_mem_hyp_368 σ
        _ = _ := by ring) h_eq_hyp_2604
  refine CoreArithmeticNs152.artin_galois_prop_lem_1048 hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
