import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs3606

theorem aux_le_lem_7656 (d : ℕ) : d.factorial ^ 2 ≤ 2 ^ (d ^ 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, mul_pow]
    have h1 : (d + 1) ^ 2 ≤ 2 ^ (2 * d + 1) := by
      have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      calc (d + 1) ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (2 * d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (d + 1) ^ 2 * d.factorial ^ 2 ≤ 2 ^ (2 * d + 1) * 2 ^ (d ^ 2) := Nat.mul_le_mul h1 ih
      _ = 2 ^ ((d + 1) ^ 2) := by rw [← pow_add]; congr 1; ring

theorem log_le_lem_538 (d : ℕ) : 2 * Real.log (d.factorial : ℝ) ≤ (d : ℝ) ^ 2 := by
  have h : ((d.factorial : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (d ^ 2) := by exact_mod_cast aux_le_lem_7656 d
  have hpos : (0 : ℝ) < (d.factorial : ℝ) ^ 2 := by positivity
  have := Real.log_le_log hpos h
  rw [Real.log_pow, Real.log_pow] at this
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  push_cast at this
  nlinarith [sq_nonneg (d : ℝ), Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

theorem det_norm_le_lem {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℝ)
    (hM : ∀ i j, ‖M i j‖ ≤ c j) : ‖M.det‖ ≤ d.factorial * ∏ j, c j := by
  classical
  rw [Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin d), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ∏ j, c j := by
        gcongr with σ
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        gcongr with i _
        exact hM _ _
    _ = d.factorial * ∏ j, c j := by simp [Fintype.card_perm]

variable {F : Type} [Field F] [NumberField F]

theorem place_alg_hom_eq_lem (g : ℝ → ℝ) (x : F) :
    ∏ φ : F →ₐ[ℚ] ℂ, g ‖φ x‖ = ∏ w : InfinitePlace F, g (w x) ^ w.mult := by
  classical
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => g ‖f x‖)
      (fun φ => g ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g ‖φ x‖)]
  have (w : InfinitePlace F) (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      g ‖φ x‖ = g (w x) := by rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  simp_rw [Finset.prod_congr rfl (this _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]

omit [NumberField F] in
theorem i_sup_eq_of_place_lem (w : InfinitePlace F) (a : F) (n : ℕ) :
    (⨆ i, w (![a, (n : F)] i)) = max (w a) n := by
  have hn : w (n : F) = n := by
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, map_natCast, Complex.norm_natCast]
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> simp [hn]
  · apply max_le
    · exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp)
    · exact le_ciSup_of_le (Finite.bddAbove_range _) 1 (by simp [hn])

theorem aux_sym_2048 (θ : F) (hθ : ℚ⟮θ⟯ = ⊤) :
    |(discr F : ℝ)| ≤
      ((finrank ℚ F).factorial : ℝ) ^ 2 * mulHeight₁ θ ^ (2 * (finrank ℚ F - 1)) := by
  classical
  set d := finrank ℚ F with hd
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow θ
  have h_step_27243 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let f : Fin d → 𝓞 F := fun i => (n : 𝓞 F) ^ (d - 1 - (i : ℕ)) * a ^ (i : ℕ)
  have hf (i : Fin d) : ((f i : 𝓞 F) : F) = ((n : ℚ) ^ (d - 1)) • θ ^ (i : ℕ) := by
    have := i.isLt
    have h1 : ((f i : 𝓞 F) : F) = (n : F) ^ (d - 1 - (i : ℕ)) * (a : F) ^ (i : ℕ) := by simp [f]
    rw [h1, ← hna, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    simp [Algebra.smul_def]
  have aux_sym_8921 : (minpoly ℚ θ).natDegree = d := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
      IntermediateField.finrank_top']
  have h_step_3260 : LinearIndependent ℚ (fun i : Fin d => θ ^ (i : ℕ)) := by
    have := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast aux_sym_8921.symm) (Fin.cast_injective _)
    simpa [Function.comp_def] using this
  have h_step_55727 : LinearIndependent ℚ (fun i => ((f i : 𝓞 F) : F)) := by
    have hu : ((n : ℚ) ^ (d - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
    have := h_step_3260.units_smul (fun _ => Units.mk0 _ hu)
    convert this using 1
    ext i
    rw [hf]
    rfl
  have hpos : 0 < d := finrank_pos
  have : Nonempty (Fin d) := ⟨⟨0, hpos⟩⟩
  let e := basisOfLinearIndependentOfCardEqFinrank h_step_55727 (by simp [d])
  have h_step_804 : Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) ≠ 0 := by
    have := Algebra.discr_not_zero_of_basis ℚ e
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = d := by
    rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  let eqv := Fintype.equivFinOfCardEq hcard
  let b := (RingOfIntegers.basis F).reindex eqv
  let P := b.toMatrix f
  have hQ : Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) =
      ((P.det : ℤ) : ℚ) ^ 2 * (discr F : ℚ) := by
    let P' : Matrix (Fin d) (Fin d) ℚ := (Int.castRingHom ℚ).mapMatrix P
    have h1 : (fun i => ((f i : 𝓞 F) : F)) =
        Matrix.vecMul (⇑(integralBasis F) ∘ ⇑eqv.symm) (P'.map (algebraMap ℚ F)) := by
      funext j
      have := congrArg (algebraMap (𝓞 F) F) (b.sum_toMatrix_smul_self f j)
      rw [RingOfIntegers.coe_eq_algebraMap, ← this, map_sum]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, P, P', integralBasis_apply, Basis.reindex_apply, zsmul_eq_mul, mul_comm]
    rw [h1, Algebra.discr_of_matrix_vecMul, Algebra.discr_reindex, ← coe_discr]
    congr 2
    exact ((Int.castRingHom ℚ).map_det P).symm
  let x : Fin 2 → 𝓞 F := ![a, (n : 𝓞 F)]
  let J : Ideal (𝓞 F) := Ideal.span (Set.range x)
  have haJ : a ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have h_step_15334 : (n : 𝓞 F) ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have hmem (i : Fin d) : f i ∈ J ^ (d - 1) := by
    have := i.isLt
    have aux_sym_5952 : J ^ (d - 1) = J ^ (d - 1 - (i : ℕ)) * J ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [aux_sym_5952]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h_step_15334 _) (Ideal.pow_mem_pow haJ _)
  have hidx : (Ideal.absNorm (J ^ (d - 1)) : ℝ) ≤ |(P.det : ℝ)| := by
    have hfz : LinearIndependent ℤ f := by
      have h1 : LinearIndependent ℤ (fun i => ((f i : 𝓞 F) : F)) :=
        h_step_55727.restrict_scalars (by intro r s h; simpa using h)
      exact LinearIndependent.of_comp ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ) h1
    let N := Submodule.span ℤ (Set.range f)
    have aux_sym_6395 := Submodule.natAbs_det_basis_change b N (Basis.span hfz)
    have h_step_51398 : b.det (Subtype.val ∘ ⇑(Basis.span hfz)) = P.det := by
      rw [Basis.det_apply]
      congr 2
      funext i
      simp [Basis.span_apply]
    rw [h_step_51398] at aux_sym_6395
    have hle : N.toAddSubgroup ≤ (J ^ (d - 1)).toAddSubgroup := by
      have : N ≤ (J ^ (d - 1)).restrictScalars ℤ :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
      intro y hy
      exact this hy
    have hdvd := AddSubgroup.index_dvd_of_le hle
    rw [← Ideal.absNorm_eq_index] at hdvd
    have h_step_46642 : N.toAddSubgroup.index = P.det.natAbs := by rw [aux_sym_6395]; rfl
    rw [h_step_46642] at hdvd
    have hP0 : P.det ≠ 0 := by
      intro h0
      apply h_step_804
      rw [hQ, h0]
      simp
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hP0) hdvd
    calc (Ideal.absNorm (J ^ (d - 1)) : ℝ) ≤ (P.det.natAbs : ℝ) := by exact_mod_cast this
      _ = |(P.det : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hH : mulHeight₁ θ * Ideal.absNorm J = ∏ w : InfinitePlace F, (max (w a) n) ^ w.mult := by
    have h_step_23956 : θ = (a : F) / (n : F) := by rw [← hna]; field_simp
    have hx0 : x ≠ 0 := by
      intro h
      have := congrFun h 1
      simp [x] at this
      exact hn this
    have h1 := absNorm_mul_finprod_finitePlace_eq_one hx0
    have h2 : (∏ᶠ v : FinitePlace F, ⨆ i, v (![(a : F), (n : F)] i)) =
        ∏ᶠ v : FinitePlace F, ⨆ i, v ((x i : 𝓞 F) : F) := by
      congr 1
      funext v
      congr 1
      funext i
      fin_cases i <;> simp [x]
    have hy0 : ![(a : F), (n : F)] ≠ 0 := by
      intro h
      have := congrFun h 1
      simp at this
      exact hn this
    rw [h_step_23956, mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hy0, h2, mul_assoc,
      mul_comm _ (Ideal.absNorm J : ℝ)]
    change _ * ((Ideal.absNorm J : ℝ) * _) = _
    rw [h1, mul_one]
    exact Finset.prod_congr rfl fun w _ => by rw [i_sup_eq_of_place_lem]
  have h_step_49479 : |((Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) : ℚ) : ℝ)| ≤
      ((d.factorial : ℝ) * (∏ w : InfinitePlace F, (max (w a) n) ^ w.mult) ^ (d - 1)) ^ 2 := by
    have h_step_50144 : Fintype.card (F →ₐ[ℚ] ℂ) = d := AlgHom.card ℚ F ℂ
    let σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq h_step_50144).symm
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
      (fun i => ((f i : 𝓞 F) : F)) σ
    set M := Algebra.embeddingsMatrixReindex ℚ ℂ (fun i => ((f i : 𝓞 F) : F)) σ with h_step_20107
    have hM : ∀ i j, ‖M i j‖ ≤ (max ‖σ j (a : F)‖ n) ^ (d - 1) := by
      intro i j
      have := i.isLt
      have h_step_41914 : M i j = (n : ℂ) ^ (d - 1 - (i : ℕ)) * (σ j (a : F)) ^ (i : ℕ) := by
        simp [h_step_20107, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix_apply, f]
      rw [h_step_41914, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      calc (n : ℝ) ^ (d - 1 - (i : ℕ)) * ‖σ j (a : F)‖ ^ (i : ℕ)
          ≤ (max ‖σ j (a : F)‖ n) ^ (d - 1 - (i : ℕ)) * (max ‖σ j (a : F)‖ n) ^ (i : ℕ) := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have aux_sym_6395 := det_norm_le_lem M _ hM
    have aux_sym_8200 : ∏ j, (max ‖σ j (a : F)‖ n) ^ (d - 1) =
        (∏ w : InfinitePlace F, (max (w a) n) ^ w.mult) ^ (d - 1) := by
      rw [Finset.prod_pow, Equiv.prod_comp σ (fun τ => max ‖τ (a : F)‖ (n : ℝ)),
        place_alg_hom_eq_lem (fun t => max t n)]
    have h2 : |((Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) : ℚ) : ℝ)| = ‖M.det‖ ^ 2 := by
      rw [← norm_pow, ← h1]
      simp
    rw [h2, ← aux_sym_8200]
    gcongr
  have hQR : |((Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) : ℚ) : ℝ)| =
      (P.det : ℝ) ^ 2 * |(discr F : ℝ)| := by
    rw [hQ, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_intCast, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
  have h_step_49122 : 0 < ∏ w : InfinitePlace F, (max (w a) n) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (lt_of_lt_of_le
      (by exact_mod_cast Nat.pos_of_ne_zero hn) (le_max_right _ _)) _
  have h_step_8519 : 0 ≤ mulHeight₁ θ := zero_le_one.trans (one_le_mulHeight₁ θ)
  have aux_sym_6804 : 0 < (Ideal.absNorm J : ℝ) := by
    rcases (Nat.cast_nonneg (Ideal.absNorm J) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← hH, ← h, mul_zero] at h_step_49122
      exact absurd h_step_49122 (lt_irrefl 0)
  have h_step_3316 : (Ideal.absNorm J : ℝ) ^ (d - 1) ≤ |(P.det : ℝ)| := by
    rw [map_pow, Nat.cast_pow] at hidx
    exact hidx
  have key : (Ideal.absNorm J : ℝ) ^ (2 * (d - 1)) * |(discr F : ℝ)| ≤
      (Ideal.absNorm J : ℝ) ^ (2 * (d - 1)) *
        ((d.factorial : ℝ) ^ 2 * mulHeight₁ θ ^ (2 * (d - 1))) := by
    calc (Ideal.absNorm J : ℝ) ^ (2 * (d - 1)) * |(discr F : ℝ)|
        = ((Ideal.absNorm J : ℝ) ^ (d - 1)) ^ 2 * |(discr F : ℝ)| := by ring
      _ ≤ |(P.det : ℝ)| ^ 2 * |(discr F : ℝ)| := by gcongr
      _ = |((Algebra.discr ℚ (fun i => ((f i : 𝓞 F) : F)) : ℚ) : ℝ)| := by rw [hQR, sq_abs]
      _ ≤ ((d.factorial : ℝ) * (∏ w : InfinitePlace F, (max (w a) n) ^ w.mult) ^ (d - 1)) ^ 2 :=
        h_step_49479
      _ = (Ideal.absNorm J : ℝ) ^ (2 * (d - 1)) *
            ((d.factorial : ℝ) ^ 2 * mulHeight₁ θ ^ (2 * (d - 1))) := by
        rw [← hH]
        ring
  exact le_of_mul_le_mul_left key (pow_pos aux_sym_6804 _)

end AuxNs3606

theorem aux_lem_10556 : AuxNs3606 := by
  intro F _ _ θ hθ
  have h := AuxNs3606.aux_sym_2048 θ hθ
  set d := finrank ℚ F
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hH : 0 < mulHeight₁ θ := lt_of_lt_of_le one_pos (one_le_mulHeight₁ θ)
  have hpos : 0 < d := finrank_pos
  calc Real.log |(discr F : ℝ)|
      ≤ Real.log ((d.factorial : ℝ) ^ 2 * mulHeight₁ θ ^ (2 * (d - 1))) := Real.log_le_log hD h
    _ = 2 * Real.log d.factorial + ((2 * (d - 1) : ℕ) : ℝ) * logHeight₁ θ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          logHeight₁_eq_log_mulHeight₁]
        push_cast
        ring
    _ ≤ _ := by
        have := AuxNs3606.log_le_lem_538 d
        have hc : ((2 * (d - 1) : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
          rw [Nat.cast_mul, Nat.cast_sub hpos]
          push_cast
          ring
        rw [hc]
        linarith

end aux_sym_5167.aux_sym_7962.AuxNs1254
