import Proofs.Polynomial.PolyRingHomAlgHomEq2
import Proofs.MvPolynomial.MvpolyPolyLocalization2
import Proofs.WittVector.WittNumberFieldMvpoly5

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_6623 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N) *
      (auxDef_5863 a N + (3 * N + 1) * (3 * a * N + 1) + auxDef_8193 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N) *
      (auxDef_5863 a N + (2 * N + 1) * (2 * a * N + 1) + auxDef_12128 a N + 3)

theorem mvpoly_eq_of_ring_hom_lem_17 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    mvpolyPolyAevalDef_18 (G.map (MvPolynomial.map φ)) = (mvpolyPolyAevalDef_18 G).map (mapRingHom φ) := by
  unfold mvpolyPolyAevalDef_18
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem poly_eq_lem_79 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    (aux_sym_3706 G).Monic ∧ (aux_sym_3706 G).natDegree = N ∧ AuxNs5388 N (a * N) (aux_sym_3706 G) ∧ aux_sym_7418 a (a * N : ℕ) (aux_sym_3706 G) := by
  have hc : ∀ i, (aux_sym_3706 G).coeff i ≠ 0 → i ≤ N ∧ ((aux_sym_3706 G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have aux_sym_11024 : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [poly_eq_lem_105 hG]; omega))
    exact ⟨aux_sym_11024, by rw [coeff_eq_lem_86]; exact poly_le_lem_115 (hG.hom i aux_sym_11024)⟩
  refine ⟨poly_lem_45 hG, poly_eq_lem_105 hG, ⟨(poly_eq_lem_105 hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (aux_sym_3706 G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((aux_sym_3706 G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem aux_le_lem_10066 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ aux_sym_825 a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold aux_sym_825 aux_sym_1615
  nlinarith

theorem log_le_lem_626 (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem mvpoly_of_ring_hom_lem {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    AuxNs781 a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem aux_lem_19264 (hb : polyRingHomDef_4) (hs : numberFieldMvpolyLogDef_2) (hr : numberFieldMatrixFinrankDef) (hk : polyDef_212) (hw : polyDef_215) :
    wittNumberFieldMvpolyDef auxDef_6623 := by
  have h0 := aux_lem_7076
  have hp := aux_lem_4950
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071
  have hN1 : 1 ≤ N := by have := h_step_9309.N2; omega
  have hC : 1 ≤ auxDef_5863 a N := Nat.succ_le_of_lt (by unfold auxDef_5863; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (auxDef_5863 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ auxDef_5863 a N); linarith
  obtain ⟨h_step_35411, h_step_11313⟩ := hs a N F aux_sym_5294 Λ hΛ h_step_41516 aux_sym_4071
  obtain ⟨h_step_7086, h_step_38496, h_step_30111, h_step_35224⟩ := hr d F hd _ _ (polyMatrixDef_4 a N (mvpolyPolyAevalDef_18 aux_sym_5294)) _ hl h_step_35411
  obtain ⟨aux_sym_3964, h_step_19859, h_step_29158, h_step_47523⟩ := hr d F hd _ _ (polyMatrixDef_6 a N (mvpolyPolyAevalDef_18 aux_sym_5294)) _ hl h_step_11313
  have h_step_30462 : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := h_step_41516.aux_lem_3786 (algebraMap (𝓞 F) F)
  have h_step_52251 : (mvpolyPolyAevalDef_18 aux_sym_5294).map (mapRingHom (algebraMap (𝓞 F) F)) = aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) := (mvpoly_eq_of_ring_hom_lem_17 _ aux_sym_5294).symm
  obtain ⟨aux_sym_1617, h_step_27243, hbF, -⟩ := poly_eq_lem_79 h_step_30462
  have h_step_36847 := mvpoly_of_ring_hom_lem (algebraMap F (AlgebraicClosure F)) h_step_30462
  have h_step_12086 := aux_lem_18249 h_step_36847 h_step_9309.aux_sym_4779
  have h_step_41269 : aux_sym_3706 ((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvpoly_eq_of_ring_hom_lem_17 _ _
  rw [h_step_41269] at h_step_12086
  obtain ⟨h_step_20747, h_step_36002⟩ := h0 hk F N (aux_sym_3706 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) aux_sym_1617 h_step_27243 hN1 h_step_12086
  obtain ⟨h_step_14269, -, h_step_18412, -⟩ := hb a N (𝓞 F) (mvpolyPolyAevalDef_18 aux_sym_5294) F (algebraMap (𝓞 F) F) hN1 (by rw [h_step_52251]; exact hbF)
  rw [h_step_52251] at h_step_14269 h_step_18412
  have aux_sym_4806 := h_step_14269 fun u w hu _ hR => h_step_20747 u w hu.1 hR
  have h_step_17654 := h_step_18412 fun x y _ hy hxy => h_step_36002 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_7086 * aux_sym_3964, mul_ne_zero h_step_38496 h_step_19859, ?_, ?_⟩
  · calc aux_sym_17 (h_step_7086 * aux_sym_3964) ≤ aux_sym_17 h_step_7086 + aux_sym_17 aux_sym_3964 := aux_sym_349.aux_le_lem_3195 _ _
      _ ≤ _ := add_le_add (h_step_30111.trans (log_le_lem_626 _ _ _ _ Λ hΛ hC)) (h_step_29158.trans (log_le_lem_626 _ _ _ _ Λ hΛ hC))
      _ = (auxDef_6623 a N d : ℝ) * (1 + Λ) := by unfold auxDef_6623; push_cast; ring
  · intro p _ σ h_step_43532 hkp
    have h_step_8498 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : aux_sym_7932 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p E).mp h)
    have rR := h_step_35224 (aux_sym_7932 p) (aux_decl_983.comp σ) (h_step_8498 h_step_7086 fun h => h_step_43532 (dvd_mul_of_dvd_left h aux_sym_3964))
    have aux_sym_9080 := h_step_47523 (aux_sym_7932 p) (aux_decl_983.comp σ) (h_step_8498 aux_sym_3964 fun h => h_step_43532 (dvd_mul_of_dvd_right h h_step_7086))
    have h_step_3175 : AuxNs781 a N (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by rw [mvpoly_eq_of_witt_number_field_lem]; exact h_step_41516.aux_lem_3786 _
    have h_step_15045 : (mvpolyPolyAevalDef_18 aux_sym_5294).map (mapRingHom (aux_decl_983.comp σ)) = aux_sym_3706 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) := by
      rw [mvpoly_eq_of_witt_number_field_lem]; exact (mvpoly_eq_of_ring_hom_lem_17 _ aux_sym_5294).symm
    obtain ⟨-, hnp, aux_sym_6233, hwp⟩ := poly_eq_lem_79 h_step_3175
    obtain ⟨-, h_step_21327, -, h_step_16106⟩ := hb a N (𝓞 F) (mvpolyPolyAevalDef_18 aux_sym_5294) (aux_sym_7932 p) (aux_decl_983.comp σ) hN1 (by rw [h_step_15045]; exact aux_sym_6233)
    rw [h_step_15045] at h_step_21327 h_step_16106
    have h_step_16365 : N < p := lt_of_le_of_lt (aux_le_lem_10066 h_step_9309.a1) hkp
    by_contra hni
    rw [h_step_3175.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, aux_sym_706, hg0⟩ := hni fun h1 => by
      have := h_step_3175.deg; rw [h1, natDegree_one] at this; omega
    have hfac : aux_sym_3706 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) = aux_sym_3706 f * aux_sym_3706 g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_step_12876, h_step_49023⟩ := hp hw (aux_sym_7932 p) p a N _ (aux_sym_3706 f) (aux_sym_3706 g) hfac (hf.map _) (hg.map _)
      (by unfold aux_sym_3706; rw [hf.natDegree_map]; omega) (by unfold aux_sym_3706; rw [hg.natDegree_map]; omega) hnp h_step_16365 hwp
    rcases h_step_49023 with ⟨u, w, hu, hw', hR, aux_sym_8036⟩ | ⟨x, y, hx, hy, hxy, aux_sym_8036⟩
    · have := h_step_21327 h_step_12876 u w hu hw' hR aux_sym_8036; omega
    · have := h_step_16106 x y hx hy hxy aux_sym_8036; omega

end aux_sym_5167.D
