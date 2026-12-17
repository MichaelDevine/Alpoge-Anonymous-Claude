module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq8

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module NumberField IsDedekindDomain AuxNs4886
open scoped NNReal ENNReal

namespace NumberFieldFinrankNs13

theorem finrank_ideal_le_of_number_field_lem_10 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
  {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ}

theorem coeff_eq_of_ring_hom_complex_lem (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ) (m : AuxNs1953 L K g)
    (σ : aux_sym_7787 →+* ℂ) : m.integralRingHomAlgHomDef (σ.comp a) = ringHomComplexEnnrealDef σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis aux_sym_8036 σ).symm

theorem aux_lem_30748 (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ) (m : AuxNs1953 L K g)
    (hm : m.AuxNs315) : AuxNs19 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr aux_sym_8036, fun σ => ?_⟩
  rw [← coeff_eq_of_ring_hom_complex_lem hL hB hψ m σ]
  exact hm _

end NumberFieldFinrankNs13

open NumberFieldFinrankNs13 in
public theorem aux_lem_24596 : auxDef_12308 := by
  intro h_step_10567 h_step_42221 hAB aux_sym_9614 aux_sym_7773 h_step_39847 h_step_366 h_step_43054 hN h_step_50624 R C C₀ C₃ M₂ C₂ aux_sym_5944 hR hT hS0 hC
  intro n K _ A S h_step_52168 m hm
  have hX := finrank_ideal_le_of_number_field_lem_10 K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine AuxNs303.of_number_field_lem_33 (hS0 n K A ((h_step_50624 K A).1 h0).1 S h_step_52168 m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, h_step_30039⟩ := aux_sym_5944 n K A
  obtain ⟨h_step_12408, h_step_52087, h_step_14193⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, aux_sym_2720, h_step_7003, h_step_49076, h_step_19431, hc, hloc, h_step_4221⟩ :=
    hN A.dim μ (R A.dim n) h_step_12408 K A (algebraMap K aux_sym_7787) τ u W T hg hμ h_step_52087 hτ hW hu hzar
  have hreg := aux_lem_30748 h_step_42221 hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (aux_sym_2720.2.2 _ _).1 hreg
  have h_step_54414 : ∀ σ : aux_sym_7787 →+* ℂ, ringHomComplexEnnrealDef σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ₀ x₀ := fun σ => (aux_sym_2720.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have h_step_18112 : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap aux_sym_7787 ℂ)).1
    rw [h_step_54414] at this
    simp at this
  have h_step_52517 : ∀ s : aux_sym_3292, valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * valuationEnnrealNnrealDef s φ₀ x₀ := by
    intro s
    rw [← (h_step_10567 F F s A.dim φ₀ x₀).1 c₁ h_step_18112]
    unfold valuationEnnrealNnrealDef
    rw [hc₁]
  have h_step_5457 : auxDef_10208 m :=
    h_step_366 K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ A.dim m (aux_sym_7773.1 F F (AlgHom.id aux_sym_7787 F) A.dim φ₀ x₀ _ _ c₁ aux_sym_2720.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', h_step_1732, hζ, hrel, hcone, hψ', hS, -⟩ :=
    h_step_43054 (8 * A.dim) (R A.dim n) h_step_12408 W h_step_52087 hW Ψ x' h_step_7003 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', h_step_52268⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' h_step_38438 using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext h_step_38438
  have h_step_11139 : AuxNs146 L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact h_step_49076.1)
  have h_step_10366 : φ₁' ≠ 0 := by
    rintro rfl
    exact h_step_49076.2.1 (by rw [← h_step_52268, map_zero])
  obtain ⟨⟨m', h_step_7171, h_step_10769⟩, -⟩ := (h_step_42221 L _ (8 * A.dim)).2 φ₁' x₁' h_step_11139 h_step_10366
  have h_step_12391 : ψ' m'.coeff = φ₁ := by rw [h_step_7171, h_step_52268]
  have h_step_47792 : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [h_step_10769, h_step_38438]
  have h_step_32615 : m'.AuxNs315 := by
    intro s
    obtain ⟨σ, rfl⟩ := (aux_sym_9614 L a').2.2.1 s
    rw [coeff_eq_of_ring_hom_complex_lem h_step_42221 hAB hψ' m' σ, h_step_12391, h_step_47792]
    exact h_step_49076.2.2 σ
  have h_step_49768 : auxDef_10208 m' := h_step_366 L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [h_step_12391, h_step_47792]; exact h_step_19431)
  have aux_sym_8090 := (hT (8 * A.dim)).2 (R A.dim n) h_step_12408 h_step_14193 W hW.1 L ((algebraMap aux_sym_7787 ℂ).comp a') y h_step_1732 hζ hrel F' ρ
    hcone m' h_step_32615 h_step_49768
  have h_step_14982 := AuxNs303.of_number_field_lem_33 aux_sym_8090 (add_le_add (h_step_30039 S h_step_52168 L _ y h_step_1732) le_rfl)
  have hcmp := h_step_39847 K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ h_step_18112)) hm h_step_32615 h_step_5457 (fun s => by
      rw [h_step_12391, h_step_47792, h_step_52517 s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [coeff_eq_of_ring_hom_complex_lem h_step_42221 hAB hψ m σ, coeff_eq_of_ring_hom_complex_lem h_step_42221 hAB hψ' m' σ, h_step_12391, h_step_47792, h_step_54414 σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ringHomComplexEnnrealDef σ φ₀ x₀ ^ 8 := by gcongr; exact h_step_4221 σ
        _ = _ := by ring) h_step_14982
  refine AuxNs303.of_number_field_lem_33 hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
