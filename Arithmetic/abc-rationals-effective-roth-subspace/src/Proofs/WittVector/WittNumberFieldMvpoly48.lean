import Proofs.WittVector.WittNumberFieldMvpoly50
import Proofs.NumberField.NumberFieldMvpolyPoly109
import Proofs.Polynomial.PolyRingHomAlgHom16
import Proofs.MvPolynomial.MvpolyPolyLocalization9

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial aux_sym_4249 aux_sym_5167 aux_sym_5167.D
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_6623 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + auxDef_1025 a N) *
      (auxDef_5863 a N + (3 * N + 1) * (3 * a * N + 1) + auxDef_1025 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + auxDef_12864 a N) *
      (auxDef_5863 a N + (2 * N + 1) * (2 * a * N + 1) + auxDef_12864 a N + 3)

private theorem aux_le_lem_10066 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ auxDef_3609 a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold auxDef_3609 auxDef_6314
  nlinarith

private theorem log_le_lem_626 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem witt_number_field_ne_zero_lem_2 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ aux_sym_5167.aux_sym_17 E ≤ auxDef_6623 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E →
            auxDef_3609 a N d < p →
          Irreducible (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 _ aux_sym_4071
  have hN1 : 1 ≤ N := by have := h_step_9309.N2; omega
  have hC : 1 ≤ auxDef_5863 a N := Nat.succ_le_of_lt (by unfold auxDef_5863; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (auxDef_5863 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ auxDef_5863 a N); linarith
  obtain ⟨h_step_35411, h_step_11313⟩ := number_field_mvpoly_le_lem_3 a N F aux_sym_5294 Λ hΛ h_step_41516 aux_sym_4071
  obtain ⟨h_step_7086, h_step_38496, h_step_30111, h_step_35224⟩ := number_field_matrix_ne_zero_lem_5 d F hd _ _
    (polyMatrixDef_7 a N (mvpolyPolyAevalDef_22 aux_sym_5294)) _ hl h_step_35411
  obtain ⟨aux_sym_3964, h_step_19859, h_step_29158, h_step_47523⟩ := number_field_matrix_ne_zero_lem_5 d F hd _ _
    (polyMatrixDef a N (mvpolyPolyAevalDef_22 aux_sym_5294)) _ hl h_step_11313
  have h_step_30462 : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := mvpoly_of_ring_hom_lem_4 h_step_41516 (algebraMap (𝓞 F) F)
  have h_step_52251 : (mvpolyPolyAevalDef_22 aux_sym_5294).map (mapRingHom (algebraMap (𝓞 F) F)) =
      AuxNs6255.aux_sym_3584 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := (mvpoly_eq_of_ring_hom_lem_4 _ aux_sym_5294).symm
  obtain ⟨aux_sym_1617, h_step_27243, hbF, -⟩ := poly_eq_lem_79 h_step_30462
  have hirr := aux_lem_18394 (mvpoly_of_ring_hom_lem (algebraMap F (AlgebraicClosure F)) h_step_30462)
      h_step_9309.aux_sym_4779
  rw [show AuxNs6255.aux_sym_3584 _ = _ from mvpoly_eq_of_ring_hom_lem_4 _ _] at hirr
  obtain ⟨h_step_20747, h_step_36002⟩ := poly_alg_hom_eq_zero_lem F N _ aux_sym_1617 h_step_27243 hN1 hirr
  obtain ⟨h_step_14269, -, h_step_18412, -⟩ := poly_ring_hom_ne_zero_lem_2 a N (𝓞 F) (mvpolyPolyAevalDef_22 aux_sym_5294) F
    (algebraMap (𝓞 F) F) hN1 (by rw [h_step_52251]; exact hbF)
  rw [h_step_52251] at h_step_14269 h_step_18412
  have aux_sym_4806 := h_step_14269 fun u w hu _ hR => h_step_20747 u w hu.1 hR
  have h_step_17654 := h_step_18412 fun x y _ hy hxy => h_step_36002 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_7086 * aux_sym_3964, mul_ne_zero h_step_38496 h_step_19859, ?_, fun p _ σ h_step_43532 hkp => ?_⟩
  · calc aux_sym_5167.aux_sym_17 (h_step_7086 * aux_sym_3964) ≤ aux_sym_5167.aux_sym_17 h_step_7086 + aux_sym_5167.aux_sym_17 aux_sym_3964 := aux_le_lem_10091 _ _
      _ ≤ _ := add_le_add (h_step_30111.trans (log_le_lem_626 _ _ _ _ Λ hΛ))
          (h_step_29158.trans (log_le_lem_626 _ _ _ _ Λ hΛ))
      _ = (auxDef_6623 a N d : ℝ) * (1 + Λ) := by unfold auxDef_6623; push_cast; ring
  have h_step_8498 (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : aux_sym_7932 p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p E).mp h)
  have rR := h_step_35224 (aux_sym_7932 p) (wittRingHomPrimeDef.comp σ) (h_step_8498 h_step_7086 fun h => h_step_43532 (dvd_mul_of_dvd_left h aux_sym_3964))
  have aux_sym_9080 := h_step_47523 (aux_sym_7932 p) (wittRingHomPrimeDef.comp σ) (h_step_8498 aux_sym_3964 fun h => h_step_43532 (dvd_mul_of_dvd_right h h_step_7086))
  have aux_sym_4336 : AuxNs781 a N (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by rw [mvpoly_eq_of_witt_number_field_lem]; exact mvpoly_of_ring_hom_lem_4 h_step_41516 _
  have h_step_15045 : (mvpolyPolyAevalDef_22 aux_sym_5294).map (mapRingHom (wittRingHomPrimeDef.comp σ)) = AuxNs6255.aux_sym_3584
      (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by
    rw [mvpoly_eq_of_witt_number_field_lem]; exact (mvpoly_eq_of_ring_hom_lem_4 _ aux_sym_5294).symm
  obtain ⟨-, hnp, aux_sym_6233, hwp⟩ := poly_eq_lem_79 aux_sym_4336
  obtain ⟨-, h_step_21327, -, h_step_16106⟩ := poly_ring_hom_ne_zero_lem_2 a N (𝓞 F) (mvpolyPolyAevalDef_22 aux_sym_5294) (aux_sym_7932 p)
    (wittRingHomPrimeDef.comp σ) hN1 (by rw [h_step_15045]; exact aux_sym_6233)
  rw [h_step_15045] at h_step_21327 h_step_16106
  have h_step_16365 : N < p := (aux_le_lem_10066 h_step_9309.a1).trans_lt hkp
  by_contra hni
  rw [aux_sym_4336.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, aux_sym_706, hg0⟩ := hni fun h1 => by
    have := aux_sym_4336.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨aux_sym_6653, h_step_49023⟩ := poly_ne_zero_lem_34 (aux_sym_7932 p) p a N _ (AuxNs6255.aux_sym_3584 f)
      (AuxNs6255.aux_sym_3584 g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold AuxNs6255.aux_sym_3584; rw [hf.natDegree_map]; omega)
    (by unfold AuxNs6255.aux_sym_3584; rw [hg.natDegree_map]; omega)
    hnp h_step_16365 hwp
  rcases h_step_49023 with ⟨u, w, hu, hw, hR, aux_sym_8036⟩ | ⟨x, y, hx, hy, hxy, aux_sym_8036⟩
  · have := h_step_21327 aux_sym_6653 u w hu hw hR aux_sym_8036; omega
  · have := h_step_16106 x y hx hy hxy aux_sym_8036; omega

def auxDef_9253 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem witt_number_field_ne_zero_lem :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ aux_sym_5167.aux_sym_17 E ≤ (auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E →
            auxDef_3609 a N d < p →
          MvpolyStruct a N (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (wittRingHomPrimeDef (σ α₁)) (wittRingHomPrimeDef (σ β₁)) (h_step_20242.map
              (wittRingHomPrimeDef.comp σ)) := by
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  obtain ⟨aux_sym_4126, h_step_6029, h_step_3372, h_step_34136⟩ :=
    witt_number_field_ne_zero_lem_3 a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  obtain ⟨Ei, h_step_53596, h_step_6218, h_step_53282⟩ :=
    witt_number_field_ne_zero_lem_2 a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071
  refine ⟨aux_sym_4126 * Ei, mul_ne_zero h_step_6029 h_step_53596, ?_, fun p _ σ h_step_43532 hkp => ?_⟩
  · calc aux_sym_5167.aux_sym_17 (aux_sym_4126 * Ei) ≤ aux_sym_5167.aux_sym_17 aux_sym_4126 + aux_sym_5167.aux_sym_17 Ei := aux_le_lem_10091 _ _
      _ ≤ _ := add_le_add h_step_3372 h_step_6218
      _ = _ := by simp only [auxDef_9253, Nat.cast_add]; ring
  have aux_sym_6910 : h_step_20242.IsHomogeneous (a - 1) :=
    of_mvpoly_ring_hom_lem_14 (IsFractionRing.injective (𝓞 F) F) h_step_9309.aux_sym_6910
  refine ⟨h_step_9309.a1, h_step_9309.N2, ?_, aux_sym_6910.map _, h_step_53282 p σ (fun h => h_step_43532 (dvd_mul_of_dvd_right h aux_sym_4126)) hkp,
    h_step_34136 p σ (fun h => h_step_43532 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [mvpoly_eq_of_witt_number_field_lem]
  exact mvpoly_of_ring_hom_lem_4 h_step_41516 _

end aux_sym_4781.AuxNs6255
