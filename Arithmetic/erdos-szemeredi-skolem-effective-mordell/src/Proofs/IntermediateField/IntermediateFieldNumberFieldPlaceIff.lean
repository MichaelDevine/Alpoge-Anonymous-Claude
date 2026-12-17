module
public import Proofs.NumberField.NumberFieldPlaceValuation3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential AuxNs1508

private theorem place_ideal_iff_of_intermediate_field_lem (h_step_11989 : intermediateFieldNumberFieldAlgHomDef_3) (h_step_40563 : intermediateFieldNumberFieldAlgHomDef_5)
    (hLog : intermediateFieldNumberFieldKaehlerDef) (h_step_9141 : numberFieldAlgHomComapDef) (h_step_48519 : numberFieldAlgHomDef_9)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : aux_sym_10374 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (h_step_22640 : ρ (X (aux_sym_5276 hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁) (h_step_28045 : intermediateFieldMvpolyFinrankDef hM ρ δ)
    (aux_sym_4336 : AuxNs1953.aux_sym_198 m = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • AuxNs1953.aux_sym_198 m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K')) = ⊤)
    (hw' : IsAbovePlaceInternal w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.numberFieldAlgHomDef_16 w w' O).Nonempty ∧ ∀ t ∈ m.numberFieldAlgHomDef_16 w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : aux_sym_10374 g M → K' := fun c =>
    algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) with h_step_7004
  have h_step_48649 : IntermediateField.adjoin L' (Set.range r) = ⊤ := intermediate_field_eq_of_mvpoly_alg_hom_lem_3 hM ρ htop
  have hr0 : r (aux_sym_5276 hM) = 1 := by
    simp only [h_step_7004, aux_eq_lem_744 hM ρ h_step_22640, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
    alg_hom_of_intermediate_field_lem (fun j => (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', aux_sym_1895, h_step_16916, h_step_5166, aux_sym_9233, hx0, hu, h_step_1802⟩ :=
    h_step_40563 L' K' g (aux_sym_10374 g M) r (aux_sym_5276 hM) _ w' h_step_48649 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : IsAbovePlaceInternal w w'' := of_number_field_lem_36 hw' h_step_16916
  set u : Fin g → K'' := fun j => mvpolyAlgHomSumDef hM ρ (aux_sym_1895 j.succ) / mvpolyAlgHomSumDef hM ρ (aux_sym_1895 0)
    with h_step_24134
  have hu' : AlgebraicIndependent L'' u := hu
  have h_step_54125 : mvpolyAlgHomSumDef hM ρ (aux_sym_1895 0) ≠ (0 : K'') := hx0
  have h_step_17896 : IntermediateField.adjoin L''
      (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'')) = ⊤ :=
    intermediate_field_alg_hom_lem_8 (L' := L') (K := intermediateFieldMvpolyAlgHomDef_5 hM ρ) (K' := K') htop h_step_5166
  obtain ⟨hfd, hrank⟩ := h_step_28045 L'' K'' aux_sym_1895 h_step_17896 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨h_step_13931, h_step_41784, h_step_46055, h_step_40342⟩ := h_step_11989 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, h_step_45958⟩ := prime_lt_of_number_field_lem_2 w
  have h_step_1859 : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 h_step_45958
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨h_step_29104, h_step_33417⟩ := h_step_40342 (l : L'') hlq h_step_1859
  have aux_sym_5417 := hLog L'' K'' g δ l u w'' (l : L'') h_step_13931 hl h_step_1859 hu' hfd hrank h_step_41784 h_step_46055 hlq h_step_1859
    h_step_29104 h_step_33417
  obtain ⟨aux_sym_1749, hyb, hsup, h_step_33460⟩ := place_i_sup_ne_zero_of_number_field_lem w y hy
  obtain ⟨B, hB⟩ := aux_eq_lem_11632 (k := L'') u hu' halg
  have h_step_37351 : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, h_step_9741⟩ : ∃ γ : K'', γ =
      algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'' (m₀.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K''
          (m₀.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ))) := ⟨_, rfl⟩
  have h_step_38646 : m₀.kaehlerAlgHomCoeffDef L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [AuxNs1953.kaehlerAlgHomCoeffDef, det_eq_lem_70 B, smul_smul, h_step_9741]
  have hγ : γ ≠ 0 := by
    rw [h_step_9741]
    refine mul_ne_zero ?_ (det_ne_zero_of_submodule_lem B _ (submodule_eq_lem_6 _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact of_intermediate_field_lem_49 (fun j => (m₀.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field h_step_17896
  have h_step_18381 : m₀.kaehlerAlgHomCoeffDef L'' K'' ≠ 0 := by
    rw [h_step_38646]
    exact smul_ne_zero hγ (aux_ne_zero_lem_671 B)
  obtain ⟨Y, h_step_26718⟩ : ∃ Y : K'', Y = algebraMap L K'' (y aux_sym_1749 ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [h_step_26718]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, h_step_10192⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y aux_sym_1749 ^ 2) • m₀.kaehlerAlgHomCoeffDef L'' K'') := by
    rw [h_step_37351, h_step_38646, ← h_step_26718, smul_smul, smul_smul, h_step_10192, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' aux_sym_1749 aux_sym_1895 β hyb h_step_54125 h_step_18381 hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ h_step_13931 :=
    fun e he => (h_step_46055 e).2 he
  have h_step_11422 : ∀ j, u j ∈ h_step_13931 := by
    intro j
    have h := (h_step_41784 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have h_step_11470 : (N₁ : K'') * β ∈ h_step_13931 := by
    refine aux_mem_lem_2585 h_step_13931 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨aux_sym_7980, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (aux_sym_9233 _ _)
    · show algebraMap L K'' (y c / y aux_sym_1749) ∈ h_step_13931
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((alg_hom_iff_lem_13 hw'' _).2 (h_step_33460 c))
    · refine aux_mem_lem_2585 h_step_13931 _ ?_ _ (h_step_1802 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact h_step_11422 j
  have h_step_54887 := h_step_48519 g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) m m₀ a L'' K'' aux_sym_4336
  have h_step_23215 : ∀ t ∈ m.numberFieldAlgHomDef_16 w w'' h_step_13931,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, aux_sym_7472, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := aux_mem_lem_1938 h_step_13931 u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      h_step_54887 (h_step_26718 ▸ hβ) h_step_11470 aux_sym_5417 hC hY aux_sym_7472
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y aux_sym_1749 ^ 2))) ≤ 1 := by
      refine (h_step_46055 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, h_step_26718,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (lt_of_prime_lem_4 g δ l hl)
    exact place_log_le_of_number_field_lem_5 hw'' a (y aux_sym_1749) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨h_step_6012, h_step_5079⟩ := h_step_9141 g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) m w _ L' L'' K' K'' w' w'' h_step_13931
    h_step_16916 h_step_46055 h_step_23215
  have h_step_12667 := ideal_ne_zero_of_number_field_lem w
  have h_step_48168 : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact h_step_12667.1
  have h_step_7693 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 h_step_12667.2
  obtain ⟨h_step_35305, -⟩ := h_step_40342 _ h_step_48168 h_step_7693
  have h_step_26664 : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ h_step_13931.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := h_step_35305 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ h_step_13931
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨h_step_13931.comap (algebraMap K' K''), h_step_6012, h_step_26664, ?_, h_step_5079⟩
  have h_step_16173 : ∀ j, algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set aux_sym_8594 : Fin g → K'ˣ := fun j => Units.mk0 _ (h_step_16173 j)
  obtain ⟨k, hk⟩ := h_step_26664 (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
    ∏ j, (aux_sym_8594 j : K'))
  have h_step_22345 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact h_step_12667.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero h_step_22345),
    ⟨1, fun _ => _, fun _ => aux_sym_8594, fun _ => hk, ?_⟩, rfl⟩
  rw [AuxNs1953.kaehlerAlgHomCoeffDef, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'
      (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ))) = fun j => D L' K' ((aux_sym_8594 j : K'ˣ) : K') from rfl,
    prod_lem_40]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ h_step_22345, one_pow, map_one, one_mul]

theorem aux_lem_30832 : auxDef_13304 := by
  intro h_step_11989 h_step_40563 hLog h_step_9141 h_step_48519 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_step_22640 hy ha hN₁ hInt
    h_step_28045 aux_sym_4336 w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact place_ideal_iff_of_intermediate_field_lem h_step_11989 h_step_40563 hLog h_step_9141 h_step_48519 g M hM L y F ρ m m₀ a N₁ δ hN₁ h_step_22640
    hy ha hInt h_step_28045 aux_sym_4336 w L' K' w' hinj htop hw'

end aux_sym_5167.aux_sym_6953
