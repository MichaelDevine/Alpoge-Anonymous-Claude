import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldPolyDet
import Proofs.NumberField.NumberFieldMvpolyPoly12
import Proofs.Polynomial.PolyMatrixFinrankEq2
import Proofs.NumberField.NumberFieldMvpolyPolyLe12
import Proofs.Polynomial.PolyFinrankLinIndepEq
import Proofs.Polynomial.PolyRingHomCoeff

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem le_of_number_field_lem_58 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  unfold aux_sym_2211
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem aux_le_lem_1154 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : auxDef_6623 a N 1 ≤ auxDef_13136 a N := by
  set s := a + N + 2 with hs
  have aux_sym_4813 : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N ≤ 14 * s ^ 3 := by
    unfold auxDef_8193; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N ≤ 6 * s ^ 3 := by
    unfold auxDef_12128; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : auxDef_5863 a N ≤ 64 * s ^ 14 := by
    unfold auxDef_5863
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have h_step_49251 : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left aux_sym_4813 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left aux_sym_4813 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have aux_sym_6329 : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left aux_sym_4813 7)
  unfold auxDef_6623 auxDef_13136
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N) *
          (auxDef_5863 a N + (3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N) *
          (auxDef_5863 a N + (2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : auxDef_5863 a N + (3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : auxDef_5863 a N + (2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ aux_sym_6329
    _ = s ^ 24 := by ring

private theorem aux_le_lem_134 {a N : ℕ} (ha : 1 ≤ a) : N ≤ aux_sym_1615 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold aux_sym_1615
  nlinarith

theorem aux_lem_23625 : auxDef_12668 auxDef_13136 := by
  have h0 := aux_lem_7076
  have hp := aux_lem_4950
  intro a N F _ _ aux_sym_5294 α₁ β₁ h_step_20242 Λ hD
  have hΛ := hD.nonneg
  have h_step_41516 := hD.form
  have h_step_9309 := hD.data
  have aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := h_step_9309.N2; omega
  have hC : 1 ≤ auxDef_5863 a N := Nat.succ_le_of_lt (by unfold auxDef_5863; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (auxDef_5863 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ auxDef_5863 a N); linarith
  obtain ⟨h_step_35411, h_step_11313⟩ := aux_lem_29557 a N F aux_sym_5294 Λ hΛ h_step_41516 aux_sym_4071
  obtain ⟨h_step_7086, h_step_38496, h_step_30111, h_step_35224⟩ := aux_lem_28738 F _ _ (polyMatrixDef_4 a N (mvpolyPolyAevalDef_18 aux_sym_5294)) _ hl h_step_35411
  obtain ⟨aux_sym_3964, h_step_19859, h_step_29158, h_step_47523⟩ := aux_lem_28738 F _ _ (polyMatrixDef_6 a N (mvpolyPolyAevalDef_18 aux_sym_5294)) _ hl h_step_11313
  have h_step_30462 : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := h_step_41516.aux_lem_3786 (algebraMap (𝓞 F) F)
  have h_step_52251 : (mvpolyPolyAevalDef_18 aux_sym_5294).map (mapRingHom (algebraMap (𝓞 F) F)) = aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := (mvpoly_eq_of_ring_hom_lem_17 _ aux_sym_5294).symm
  obtain ⟨aux_sym_1617, h_step_27243, hbF, -⟩ := poly_eq_lem_79 h_step_30462
  have h_step_36847 := mvpoly_of_ring_hom_lem (algebraMap F (AlgebraicClosure F)) h_step_30462
  have h_step_12086 := aux_lem_18249 h_step_36847 h_step_9309.aux_sym_4779
  have h_step_41269 : aux_sym_3706 ((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvpoly_eq_of_ring_hom_lem_17 _ _
  rw [h_step_41269] at h_step_12086
  obtain ⟨h_step_20747, h_step_36002⟩ := h0 aux_lem_23543 F N (aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) aux_sym_1617 h_step_27243 hN1 h_step_12086
  obtain ⟨h_step_14269, -, h_step_18412, -⟩ := aux_lem_19160 a N (𝓞 F) (mvpolyPolyAevalDef_18 aux_sym_5294) F (algebraMap (𝓞 F) F) hN1 (by rw [h_step_52251]; exact hbF)
  rw [h_step_52251] at h_step_14269 h_step_18412
  have aux_sym_4806 := h_step_14269 fun u w hu _ hR => h_step_20747 u w hu.1 hR
  have h_step_17654 := h_step_18412 fun x y _ hy hxy => h_step_36002 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_7086 * aux_sym_3964, mul_ne_zero h_step_38496 h_step_19859, ?_, ?_⟩
  · have h_step_33566 := log_le_lem_626 1 ((3 * N + 1) * (3 * a * N + 1)) (auxDef_8193 a N) _ Λ hΛ hC
    have aux_sym_9270 := log_le_lem_626 1 ((2 * N + 1) * (2 * a * N + 1)) (auxDef_12128 a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at h_step_33566 aux_sym_9270
    calc aux_sym_2211 (h_step_7086 * aux_sym_3964) ≤ aux_sym_2211 h_step_7086 + aux_sym_2211 aux_sym_3964 := le_of_number_field_lem_58 _ _
      _ ≤ _ := add_le_add (h_step_30111.trans h_step_33566) (h_step_29158.trans aux_sym_9270)
      _ = (auxDef_6623 a N 1 : ℝ) * (1 + Λ) := by unfold auxDef_6623; push_cast; ring
      _ ≤ (auxDef_13136 a N : ℝ) * (1 + Λ) := by
        gcongr
        exact aux_le_lem_1154 h_step_9309.a1 h_step_9309.N2
  · intro p _ σ hu hkp
    have h_step_8498 : ∀ E : 𝓞 F, IsUnit (σ E) → (aux_decl_983.comp σ) E ≠ 0 := fun E hE =>
      (hE.map aux_decl_983).ne_zero
    have rR := h_step_35224 (aux_sym_7932 p) (aux_decl_983.comp σ) (h_step_8498 h_step_7086 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have aux_sym_9080 := h_step_47523 (aux_sym_7932 p) (aux_decl_983.comp σ) (h_step_8498 aux_sym_3964 (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have h_step_3175 : AuxNs781 a N (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by rw [mvpoly_eq_of_witt_number_field_lem]; exact h_step_41516.aux_lem_3786 _
    have h_step_15045 : (mvpolyPolyAevalDef_18 aux_sym_5294).map (mapRingHom (aux_decl_983.comp σ)) = aux_sym_3706 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by
      rw [mvpoly_eq_of_witt_number_field_lem]; exact (mvpoly_eq_of_ring_hom_lem_17 _ aux_sym_5294).symm
    obtain ⟨-, hnp, aux_sym_6233, hwp⟩ := poly_eq_lem_79 h_step_3175
    obtain ⟨-, h_step_21327, -, h_step_16106⟩ := aux_lem_19160 a N (𝓞 F) (mvpolyPolyAevalDef_18 aux_sym_5294) (aux_sym_7932 p) (aux_decl_983.comp σ) hN1 (by rw [h_step_15045]; exact aux_sym_6233)
    rw [h_step_15045] at h_step_21327 h_step_16106
    have h_step_16365 : N < p := lt_of_le_of_lt (aux_le_lem_134 h_step_9309.a1) hkp
    by_contra hni
    rw [h_step_3175.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, aux_sym_706, hg0⟩ := hni fun h1 => by
      have := h_step_3175.deg; rw [h1, natDegree_one] at this; omega
    have hfac : aux_sym_3706 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) = aux_sym_3706 f * aux_sym_3706 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_step_12876, h_step_49023⟩ := hp aux_lem_7209 (aux_sym_7932 p) p a N _ (aux_sym_3706 f) (aux_sym_3706 g) hfac (hf.map _) (hg.map _)
      (by unfold aux_sym_3706; rw [hf.natDegree_map]; omega) (by unfold aux_sym_3706; rw [hg.natDegree_map]; omega) hnp h_step_16365 hwp
    rcases h_step_49023 with ⟨u, w, hu, hw', hR, aux_sym_8036⟩ | ⟨x, y, hx, hy, hxy, aux_sym_8036⟩
    · have := h_step_21327 h_step_12876 u w hu hw' hR aux_sym_8036; omega
    · have := h_step_16106 x y hx hy hxy aux_sym_8036; omega

end aux_sym_5167.aux_sym_10058
