module
public import Proofs.AbelianHeights.AbelianHeightsNs550AbelianHeights798
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open AbcStatement Real Module NumberField
open scoped Classical

private lemma log_norm_le_lem_8 {z w : ℂ} (hzw : w * 108 ^ 3 = z ^ 3) :
    Real.log (1 + ‖z‖) ≤ 5 + Real.log (max 1 ‖w‖) / 3 := by
  have hn : ‖w‖ * 108 ^ 3 = ‖z‖ ^ 3 := by
    have := congrArg norm hzw
    simpa [norm_mul, norm_pow] using this
  have h_step_hyp_21172 := norm_nonneg z
  set m := max 1 (‖z‖ / 108) with hm
  have h1 : 1 + ‖z‖ ≤ 109 * m := by
    have ha : 1 ≤ m := le_max_left _ _
    have hb : ‖z‖ / 108 ≤ m := le_max_right _ _
    rcases le_total ‖z‖ 108 with h | h
    · linarith
    · linarith
  have h3 : m ^ 3 = max 1 ‖w‖ := by
    rcases le_total ‖z‖ 108 with h | h
    · have hm' : m = 1 := max_eq_left (by rw [div_le_one (by norm_num)]; exact h)
      have hw : ‖w‖ ≤ 1 := by
        have : ‖z‖ ^ 3 ≤ 108 ^ 3 := pow_le_pow_left₀ h_step_hyp_21172 h 3
        nlinarith
      rw [hm', max_eq_left hw]
      norm_num
    · have hm' : m = ‖z‖ / 108 := max_eq_right (by rw [one_le_div (by norm_num)]; exact h)
      have hw : 1 ≤ ‖w‖ := by
        have : (108 : ℝ) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
        nlinarith
      rw [hm', max_eq_right hw, div_pow, ← hn]
      field_simp
  have h_lt_hyp_344 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have diff_on_diff_exists_lem_8 : Real.log (1 + ‖z‖) ≤ Real.log 109 + Real.log m := by
    rw [← Real.log_mul (by norm_num) h_lt_hyp_344.ne']
    exact Real.log_le_log (by positivity) h1
  have hlm : Real.log m = Real.log (max 1 ‖w‖) / 3 := by
    rw [← h3, Real.log_pow]
    push_cast
    ring
  have h_eq_hyp_7148 : Real.log 109 ≤ 5 := by
    have h_log_le_hyp_420 : Real.log 109 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h_log_le_hyp_420
    have := Real.log_two_lt_d9
    push_cast at h_log_le_hyp_420
    linarith
  linarith

private lemma mvpoly_poly_supp_mem_lem_100 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (MvPolynomial.rename f Q).support, |((MvPolynomial.rename f Q).coeff m : ℝ)| =
      ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| := by
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro x _ y _ hxy
    exact Finsupp.mapDomain_injective hf hxy

private lemma mvpoly_poly_tot_deg_le_lem_256 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ (MvPolynomial.rename f Q).totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f Q).support := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have := MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this


private lemma log_height_finrank_eq_lem_2 {F : Type} [Field F] [NumberField F] (x : F) :
    Height.logHeight₁ x = finrank ℚ F * ht x := by
  have : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht]
  field_simp

private lemma abelian_heights_prop_of_mvpoly_poly_lem_18 (h_step_hyp_14894 : WittSubspaceNs690) (h_step_hyp_38680 : MvpolyPolyLogHeightStruct34)
    (h_step_hyp_53692 : WittSubspaceNs216) (InfPlacePrimeCardStruct : IsMatrixPrimeZmodExistsPred4) (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hp : 3 ≤ p) (h_step_hyp_49662 : IsMatrixZmodPropPred4 L j Λ A)
    (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L)
    (zmodDef_48 : ∀ i, val i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      val i = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∨
        val i = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a))
    (hγ : ((γ : Algebraic2) : ℂ) = MvPolynomial.aeval val P) (h_le_hyp_8336 : γ ≠ 0) :
    -Real.log ‖((γ : Algebraic2) : ℂ)‖ ≤
      finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * (finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3)) := by
  obtain ⟨M, _, c, β, h_eq_hyp_9294, hc, hβ, hinf, hfin⟩ := InfPlacePrimeCardStruct p L j Λ A hp h_step_hyp_49662
  choose b h_lt_hyp_316 h_step_hyp_47270 using fun i => hβ (val i) (zmodDef_48 i)
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let _ : Algebra L M := (IntermediateField.inclusion h_eq_hyp_9294).toRingHom.toAlgebra
  let φ : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hφ : Function.Injective φ := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let α : s → M := fun i => b i
  have hγ' : MvPolynomial.aeval α Q = algebraMap L M γ := by
    apply hφ
    rw [show φ (algebraMap L M γ) = ((γ : Algebraic2) : ℂ) from rfl, hγ, MvPolynomial.aeval_rename,
      MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (φ.comp (algebraMap ℤ M)) (algebraMap ℤ ℂ)]
    exact congrArg (fun f => MvPolynomial.eval₂Hom (algebraMap ℤ ℂ) f Q) (funext fun i => h_step_hyp_47270 i)
  have hc3 : c ^ 3 = algebraMap L M j := by
    apply hφ
    rw [map_pow, show φ (algebraMap L M j) = ((j : Algebraic2) : ℂ) from rfl,
      show φ c = ((c : Algebraic2) : ℂ) from rfl, hc]
    have hj := h_step_hyp_49662.2.1
    field_simp
    linear_combination -hj
  have h_dvd_hyp_248 : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_le_hyp_11060 : Height.logHeight₁ c = finrank ℚ M * ht j / 3 := by
    have := Height.logHeight₁_pow c 3
    rw [hc3, log_height_finrank_eq_lem_2, witt_subspace_eq_lem_1570] at this
    push_cast at this
    linarith
  have hE := h_step_hyp_38680 M s α Q
  have hPl := h_step_hyp_53692 M s α c (2 * p) (10 ^ 16) (by omega) (by norm_num)
    (fun v i => by have := hinf (b i) (h_lt_hyp_316 i) v; push_cast; exact this)
    (fun v i => hfin (b i) (h_lt_hyp_316 i) v)
  rw [hγ', log_height_finrank_eq_lem_2, witt_subspace_eq_lem_1570] at hE
  push_cast at hPl
  have h_norm_lt_hyp_22 : Real.log (10 ^ 16 : ℝ) ≤ 45 := by
    have h1 : Real.log (10 ^ 16 : ℝ) ≤ 64 * Real.log 2 := by
      calc Real.log (10 ^ 16 : ℝ) ≤ Real.log (2 ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have h_eq_hyp_7622 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h2p : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by norm_cast; omega)
  set K := 45 + 6 * Real.log (2 * p) + 2 * ht j / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : Height.logHeight (fun i : Option s => i.elim 1 α) ≤ finrank ℚ M * K := by
    rw [h_le_hyp_11060] at hPl
    have matrix_linear_eq_lem_5150 : (finrank ℚ M : ℝ) * K = finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
        2 * (finrank ℚ M * ht j / 3) := by
      rw [hK]
      ring
    calc _ ≤ finrank ℚ M * (Real.log (10 ^ 16) + 6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := hPl
      _ = finrank ℚ M * Real.log (10 ^ 16) + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by ring
      _ ≤ finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by
            gcongr
      _ = _ := matrix_linear_eq_lem_5150.symm
  have h_step_hyp_53686 : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  have h_exp_le_hyp_114 : (finrank ℚ M : ℝ) * ht γ ≤ finrank ℚ M *
      (Real.log (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) + Q.totalDegree * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hα h_step_hyp_53686]
  have h_eq_hyp_406 := le_of_mul_le_mul_left h_exp_le_hyp_114 h_dvd_hyp_248
  have h_step_hyp_3590 : ((γ : Algebraic2) : ℂ) ≠ 0 := fun h0 => h_le_hyp_8336 (Subtype.ext (Subtype.ext h0))
  have hinv := h_step_hyp_14894 L γ⁻¹
  rw [← log_height_finrank_eq_lem_2, Height.logHeight₁_inv, log_height_finrank_eq_lem_2] at hinv
  have hcoe : (((γ⁻¹ : L) : Algebraic2) : ℂ) = (((γ : L) : Algebraic2) : ℂ)⁻¹ := by
    push_cast
    rfl
  rw [hcoe, norm_inv] at hinv
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -Real.log ‖((γ : Algebraic2) : ℂ)‖ ≤ finrank ℚ L * ht γ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr h_step_hyp_3590)) (le_max_right _ _)).trans hinv
  rw [mvpoly_poly_supp_mem_lem_100 Subtype.val_injective]
  have IsPolyCoeffNatDegLePred6 : (Q.totalDegree : ℝ) ≤ (MvPolynomial.rename Subtype.val Q).totalDegree := by
    exact_mod_cast mvpoly_poly_tot_deg_le_lem_256 Subtype.val_injective Q
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_406 hd.le, mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6
    (mul_nonneg hd.le hK0)]

theorem finrank_le_lem_340 : IsAbelianHeightsEqPred534 := by
  intro h_step_hyp_14894 h_step_hyp_38680 h_step_hyp_53692 InfPlacePrimeCardStruct core_arithmetic_le_lem_4802 p _ L _ j Λ A l hp h_step_hyp_26672 h_step_hyp_49662 hl
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.mpr Module.finrank_pos
  have h_eq_hyp_7622 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_le_hyp_966 : 0 ≤ Real.log p := Real.log_nonneg (by norm_cast; omega)
  have h_step_hyp_60666 : 0 ≤ (finrank ℚ L : ℝ) * ht j := mul_nonneg (by linarith) h_eq_hyp_7622
  have core_arithmetic_prop_of_abs_lem_6 : 0 ≤ (finrank ℚ L : ℝ) * Real.log p := mul_nonneg (by linarith) h_log_le_hyp_966
  rw [tensorLiouvilleDef_6] at hl
  have hG : Real.log (1 + ‖Λ.g₂‖) ≤ 5 + finrank ℚ L * ht j / 3 := by
    have h1 := log_norm_le_lem_8 h_step_hyp_49662.2.1
    have h2 := h_step_hyp_14894 L j
    linarith
  obtain ⟨hs1, det_eq_lem_132⟩ := core_arithmetic_le_lem_4802 Λ h_step_hyp_26672 h_step_hyp_49662.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < 1 + ‖Λ.g₂‖ := by positivity
    have h_le_hyp_11598 : Real.log 20 ≤ 4 := by
      have h1 : Real.log 20 ≤ 5 * Real.log 2 := by
        calc Real.log 20 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    calc ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := det_eq_lem_132
      _ = Real.exp (Real.log 20 + Real.log (1 + ‖Λ.g₂‖) / 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]
        ring_nf
      _ ≤ Real.exp (l / 100) := Real.exp_le_exp.mpr (by nlinarith)
  · intro ι P val γ zmodDef_48 hγ h_le_hyp_8336
    have h := abelian_heights_prop_of_mvpoly_poly_lem_18 h_step_hyp_14894 h_step_hyp_38680 h_step_hyp_53692 InfPlacePrimeCardStruct p L j Λ A hp h_step_hyp_49662 ι P val γ zmodDef_48 hγ h_le_hyp_8336
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have h_log_eq_hyp_6 : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0
    have h2 := Real.log_two_lt_d9
    have hK : finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3) ≤ l / 10 := by
      rw [h_log_eq_hyp_6, hl]
      nlinarith
    have IsPolyCoeffNatDegLePred6 : (0 : ℝ) ≤ P.totalDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK IsPolyCoeffNatDegLePred6]

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
