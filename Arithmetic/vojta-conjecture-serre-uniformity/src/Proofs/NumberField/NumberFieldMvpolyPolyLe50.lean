import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldMvpolyPolyLe44

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

private theorem aux_le_lem_5649 (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have h_step_1394 : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have h_step_21241 : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have aux_sym_9946 : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 h_step_1394
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem le_of_log_lem_37 {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (h_step_24822 : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (h_step_19628 : D ≤ a * N ^ 2) (aux_sym_6804 : 0 ≤ N) (h_step_8187 : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (aux_sym_5187 : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have h_step_41001 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have h_step_39816 : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right h_step_19628 h_step_24822
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have h_step_17581 : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans h_step_19628
  have h_step_416 : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have aux_sym_8200 : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN h_step_24822
  rw [hBe] at he1 aux_sym_5187
  linarith

theorem aux_lem_24077 : numberFieldMvpolyRingHomDef_15 auxDef_11893 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := mvpolyNormDef_2 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := of_mvpoly_lem_39 hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    log_coeff_le_of_mvpoly_lem_11 hΛ hG.form hs
  have h_step_14385 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (aux_lem_6817 _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with aux_sym_4352
  have h_step_29078 : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [h_step_14385]
    have := mvpoly_eval_eq_of_ring_hom_lem_14 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have h_step_41671 : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [h_step_14385]
    have := mvpoly_eval_eq_of_ring_hom_lem_14 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← aux_sym_4352, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) h_step_29078) h_step_41671, ?_, ?_⟩
  ·
    have h_step_18726 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.aux_sym_4420
    have h_step_24822 : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans h_step_18726
    have aux_sym_3145 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [aux_eq_zero_lem_1736, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left aux_le_lem_5814, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact h_step_18726
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := mvpoly_log_le_of_coeff_lem_2 hRh hB ![0, 1] aux_sym_3145
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      mvpoly_log_le_of_coeff_lem_2 hRh hB ![z 0, z 2] hxz
    have aux_sym_5336 := log_le_lem_584 (z 0 * m₀ * r1) r2
    have aux_sym_5555 := log_le_lem_584 (z 0 * m₀) r1
    have aux_sym_3657 := log_le_lem_584 (z 0) m₀
    have h_step_19628 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (auxDef_11893 a N : ℝ) := by
      have := aux_le_lem_5649 a N
      rw [hQ, show auxDef_11893 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have h_step_8187 : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact le_of_log_lem_37 hΛ h_step_24822 (Nat.cast_nonneg D) h_step_19628 (Nat.cast_nonneg N) h_step_8187 hK h_step_18726 hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (AuxNs265 p) := (aux_decl_983 : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have aux_sym_10939 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have aux_sym_8753 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have aux_sym_8036 : ∀ u : 𝓞 F, IsUnit (σ u) → aux_decl_983 (σ u) ≠ 0 := fun u hu' => (hu'.map aux_decl_983).ne_zero
    have h_step_23599 : aux_sym_81 (wittNumberFieldMvpolyDef_8 σ G) (derivative (wittNumberFieldMvpolyDef_8 σ G)) = MvPolynomial.map (aux_decl_983.comp σ) R := by
      have he : wittNumberFieldMvpolyDef_8 σ G = G.map (MvPolynomial.map (aux_decl_983.comp σ)) := by
        rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (aux_lem_6817 _ _ _ G _ hG.form.monic).symm
    refine ⟨mvpoly_of_ring_hom_lem_5 hG.form σ, ?_, ?_, aux_sym_8036 _ u1, aux_sym_8036 _ aux_sym_8753⟩
    · rw [h_step_23599]
      have := mvpoly_eval_eq_of_ring_hom_lem_14 (aux_decl_983.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact aux_sym_8036 r1 aux_sym_10939
    · rw [h_step_23599]
      intro h0
      exact aux_sym_8036 r2 u4 ((mvpoly_eval_eq_of_ring_hom_lem_14 (aux_decl_983.comp σ) R (z 0) (z 2)).trans h0)

end aux_sym_5167.aux_sym_10058
