module
public import Proofs.PolynomialRings.AbelianHeightsNs546WittSubspaceMvpoly
public import Proofs.AbelianHeights.AbelianHeightsNs546AbelianHeightsNe
public import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

theorem discr_abs_le_lem_22 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.core_arithmetic_le_lem_36 s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.core_arithmetic_le_lem_2840 s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.artin_galois_le_of_nat_deg_lem h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.tensor_liouville_le_lem_8 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have core_arithmetic_eq_lem_23628 : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.log_le_lem_14 h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.abelian_heights_le_lem_2 core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.log_le_lem_14 h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have h_eq_hyp_32 : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have h_step_hyp_48100 : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.tensor_liouville_le_lem_8 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h_eq_hyp_32
  have h_step_hyp_13094 := h.tensor_liouville_le_lem_8 h_step_hyp_48100 h_dvd_hyp_98
  exact hL.le h_step_hyp_13094 (by norm_num)

theorem schemes_curves_mem_lem_314 (hA : IsAbelianHeightsNeZeroPred) (hR : MatrixLinearNs1770) (hB : AbelianHeightsNs392) (hC : IsAbelianHeightsLePred54) :
    AbelianHeightsNs546 := by
  classical
  intro G G' hL hT h_le_hyp_15198 h_step_hyp_46810 h_step_hyp_40434 hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS h_eq_hyp_746 core_arithmetic_prop_lem_3428 h_step_hyp_6162 h_step_hyp_55074 s' hs' T ρ
    hleft hρ h_step_hyp_35400
  have h_eq_hyp_4704 := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.matrix_linear_le_lem_2140; omega
  have hx1 : x (.inl a₀) = 1 := by rw [h_step_hyp_55074.base, h_step_hyp_55074.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext h_step_hyp_55074.base
  have h_le_hyp_6126 : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ h_step_hyp_35400 hx1 with hex | ⟨K, _, _, w, hind, deriv_sum_eq_of_coeff_lem, v, h_step_hyp_20206⟩
  · exact .inl (abelian_heights_prop_lem_178 h_le_hyp_6126 hex)
  set E : ArtinGaloisNs758 := ArtinGaloisNs758.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have h_step_hyp_31458 : ArtinGaloisNs1996 (G s') E w (.inl a₀) (.inl ∘ T') deriv_sum_eq_of_coeff_lem x v := by rw [hT']; exact h_step_hyp_20206
  have h_step_hyp_16180 : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34 y
  have hdisc := discr_abs_le_lem_22 L
  have hsG : s ≤ G s' := hs'.trans (h_eq_hyp_4704.core_arithmetic_le_lem_36 s').le
  rcases isEmpty_or_nonempty T with hE | coeff_ne_zero_of_val_lem
  ·
    right
    have mvpoly_poly_submodule_exists_lem_6 : Specialises w x := by
      have := polynomial_rings_prop_lem_566 Sum.inl h_step_hyp_20206.mvpoly_poly_eq_lem_874
      exact this
    have hh := hB G h_eq_hyp_4704 hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE h_step_hyp_20206.lin_indep_exists_lem mvpoly_poly_submodule_exists_lem_6
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast h_step_hyp_55074.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (h_eq_hyp_4704.up (i := 1) (by simp) (by norm_num))
      have a3 := h_eq_hyp_4704.tensor_liouville_le_lem_8 a1 a2
      have polynomial_rings_le_lem_1128 : 2 ≤ G^[11] s' := (h_eq_hyp_4704.up (h_eq_hyp_4704.core_arithmetic_le_lem_2840 s') (by norm_num)).trans' (by norm_num)
      exact hL.le (h_eq_hyp_4704.tensor_liouville_le_lem_8 polynomial_rings_le_lem_1128 a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have val_fld_5206 : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold Below
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := h_step_hyp_55074.ne_zero.2
    have h_step_hyp_55312 : ∀ {e : ℕ}, e ≤ G' s' → Exceptional e (x ∘ Sum.inl ∘ T') →
        Exceptional (G' s') (fun t : T => x t) := fun he hx => by
      rw [h_step_hyp_16180] at hx; exact abelian_heights_prop_lem_178 he hx
    have h_eq_hyp_32 : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G h_eq_hyp_4704 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' deriv_sum_eq_of_coeff_lem x v E₀ f₀ hS hsG h_step_hyp_31458 h_step_hyp_55074.isOpen
      h_step_hyp_55074.ne_zero.1 hf₀ with hex | ⟨h_step_hyp_36880, h_mem_hyp_2902, h_le_hyp_4532, htan⟩
    · exact .inl (h_step_hyp_55312 h_eq_hyp_32 hex)
    rcases hR G h_eq_hyp_4704 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' deriv_sum_eq_of_coeff_lem x v hS hsG h_step_hyp_31458 with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (h_step_hyp_55312 h_eq_hyp_32 hex)
    set submoduleMatrixSubmoduleDef := G s' + 8 * (s' + 1) ^ 3 with hsK
    have h_le_hyp_5182 : G s' ≤ submoduleMatrixSubmoduleDef := Nat.le_add_right _ _
    have h_le_hyp_5822 : s ≤ submoduleMatrixSubmoduleDef := hsG.trans h_le_hyp_5182
    have hGK : G submoduleMatrixSubmoduleDef ≤ G' s' := le_trans (by
      have := abelian_heights_le_lem_6 hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (abelian_heights_le_lem_6 hL hs')
    have IsPolyCoeffNatDegLePred6 : finrank ℚ L' ≤ s := h_step_hyp_55074.degree
    have h_finrank_le_hyp_44 : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := h_le_hyp_15198 s g (matrix_linear_le_lem_536 g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS h_eq_hyp_746 h_step_hyp_55074 htan hrx
    have hK := h_step_hyp_46810 submoduleMatrixSubmoduleDef g b k 𝒞 𝓗 E L' w a₀ T' deriv_sum_eq_of_coeff_lem x v E₀ col (polynomial_rings_prop_lem_1226 h_le_hyp_5822 hS) h_eq_hyp_746 (by omega)
      (polynomial_rings_le_lem_72 h_le_hyp_5822 h_step_hyp_6162) (IsPolyCoeffNatDegLePred6.trans h_le_hyp_5822) (polynomial_rings_prop_lem_384 h_le_hyp_5182 h_step_hyp_31458) h_step_hyp_36880 h_mem_hyp_2902 ⟨f₀, h_le_hyp_4532⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (h_step_hyp_55312 hGK hex)
    have h_step_hyp_61504 : ArtinGaloisNs1996 submoduleMatrixSubmoduleDef E (w ∘ Sum.inl) a₀ T' deriv_sum_eq_of_coeff_lem (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact polynomial_rings_prop_lem_384 h_le_hyp_5182 (polynomial_rings_eq_lem_2638 h_step_hyp_31458)
    rcases h_step_hyp_40434 submoduleMatrixSubmoduleDef 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' deriv_sum_eq_of_coeff_lem y (fun t => v t ∘ Sum.inl) ((h_finrank_le_hyp_44.trans IsPolyCoeffNatDegLePred6).trans h_le_hyp_5822)
      h_step_hyp_61504 with hex | val_fld_4718
    · left
      have := polynomial_rings_prop_lem_1250 (algebraMap L L') hex
      refine h_step_hyp_55312 hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold abelianHeightsDef_280 at val_fld_4718
    rw [← hxy] at val_fld_4718
    rw [hxe] at hP hK
    have h_log_height_hyp_54 := h_step_hyp_55074.IsMvpolyPolySubmoduleExistsPred18
    have hfr := h_step_hyp_55074.frames
    rw [hxe] at h_log_height_hyp_54 hfr
    have hc0 : (0 : ℝ) ≤ G submoduleMatrixSubmoduleDef := Nat.cast_nonneg _
    have h_le_hyp_10506 : (G s : ℝ) ≤ G submoduleMatrixSubmoduleDef := by exact_mod_cast h_eq_hyp_4704.1 h_le_hyp_5822
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (IsSubmoduleMatrixDetExistsPred2 (fun e (q : E.τ × 𝓗.E) => 𝓗.derivDef_2 x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (matrix_linear_le_lem_536 g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (matrix_linear_dvd_of_ideal_prime_lem (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G submoduleMatrixSubmoduleDef * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_10506 core_arithmetic_exists_lem_828
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s submoduleMatrixSubmoduleDef g n k 𝒞.k₁ (card E.τ) (G submoduleMatrixSubmoduleDef) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.matrix_linear_le_lem_2140; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast IsPolyCoeffNatDegLePred6) (logHeight_nonneg y) hdisc hP' hK val_fld_4718
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) core_arithmetic_exists_lem_828])
      (by linarith) (by have := h_step_hyp_55074.discriminant; linarith)
    unfold Below
    have h_card_le_hyp_212 : (10 * (s + 1) ^ 3 * (G submoduleMatrixSubmoduleDef + 1) : ℝ) ≤ G' s' := by exact_mod_cast abelian_heights_le_lem_6 hL hs'
    linarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
