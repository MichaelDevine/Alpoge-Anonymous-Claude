module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel
public import Proofs.ArtinGalois.CurvesCardStruct24
import Proofs.ArtinGalois.ArtinGaloisNs2520WittSubspaceLe
import Proofs.WittSubspace.CurvesWittSubspace190
import Proofs.ArtinGalois.ArtinGaloisNs2520ArtinGaloisCard

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset
  Corollaries.Curves.ArtinGaloisNs2520

private theorem artin_galois_prop_lem_660 {T₀ T a abelianHeightsDef_240 C Hc ℓ κ H₀ H E MatrixLinearNs1324 PolynomialRingsNs1332 IsCoreArithmeticLePred110 : ℝ}
    (hT₀ : 1 ≤ T₀) (h_step_hyp_26376 : T₀ ≤ T) (ha : a ≤ T₀) (h_le_hyp_1032 : 0 ≤ abelianHeightsDef_240) (h_ne_zero_hyp_806 : abelianHeightsDef_240 ≤ T₀) (val_fld_5594 : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (h_le_hyp_8412 : 0 ≤ Hc) (h_ne_zero_hyp_124 : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (h_step_hyp_7750 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (h_step_hyp_334 : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ IsCoreArithmeticLePred110)
    (h_step_hyp_54720 : 1000 * T₀ ^ 10 ≤ MatrixLinearNs1324) (h_eq_hyp_8506 : 1000 * T ^ 10 ≤ PolynomialRingsNs1332) :
    a * (1 + H₀ + (E + abelianHeightsDef_240 * (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ))) ≤ MatrixLinearNs1324 * (1 + H₀ + E + H / IsCoreArithmeticLePred110) + PolynomialRingsNs1332 ∧
      κ * (E + (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ)) ≤ MatrixLinearNs1324 * (E + H / IsCoreArithmeticLePred110) + PolynomialRingsNs1332 := by
  have core_arithmetic_exists_lem_758 : 0 < IsCoreArithmeticLePred110 := by linarith
  have hh' : 0 ≤ H / IsCoreArithmeticLePred110 := div_nonneg hH core_arithmetic_exists_lem_758.le
  have h_eq_hyp_4966 : 1 / IsCoreArithmeticLePred110 ≤ 1 := by rw [div_le_one core_arithmetic_exists_lem_758]; exact hk
  have h_le_hyp_7672 : 0 ≤ 1 / IsCoreArithmeticLePred110 := by positivity
  have val_fld_2864 : 0 ≤ T₀ := by linarith
  have h_le_hyp_9776 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC h_ne_zero_hyp_124 h_le_hyp_8412 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have h_step_hyp_61424 : 0 ≤ C * Hc / IsCoreArithmeticLePred110 := by positivity
  have hX : C * Hc / IsCoreArithmeticLePred110 ≤ 8 * T₀ ^ 4 * (1 + H / IsCoreArithmeticLePred110) := by
    calc C * Hc / IsCoreArithmeticLePred110 ≤ 8 * T₀ ^ 4 * (1 + H) / IsCoreArithmeticLePred110 := div_le_div_of_nonneg_right h_le_hyp_9776 core_arithmetic_exists_lem_758.le
      _ = 8 * T₀ ^ 4 * (1 / IsCoreArithmeticLePred110 + H / IsCoreArithmeticLePred110) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / IsCoreArithmeticLePred110) := by gcongr
  have val_fld_1524 : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have val_fld_1694 : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have h_eq_hyp_7790 : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have val_fld_5822 : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have h_le_hyp_7550 : 1 ≤ T := hT₀.trans h_step_hyp_26376
  have h_prime_mem_hyp_6 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ h_le_hyp_7550 (by norm_num)
  have h_le_hyp_10004 : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have h_le_hyp_13196 : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ h_le_hyp_7550 (by norm_num)
  have h_ne_zero_hyp_2010 : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / IsCoreArithmeticLePred110 := by positivity
    have hinner : 1 + H₀ + (E + abelianHeightsDef_240 * (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / IsCoreArithmeticLePred110)) + 2 * T₀ * T := by
      have : abelianHeightsDef_240 * (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / IsCoreArithmeticLePred110) + 2 * T) :=
        mul_le_mul h_ne_zero_hyp_806 (by linarith) (by positivity) val_fld_2864
      linarith
    have h_eq_zero_hyp_18 : 0 ≤ 1 + H₀ + (E + abelianHeightsDef_240 * (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + abelianHeightsDef_240 * (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / IsCoreArithmeticLePred110)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner h_eq_zero_hyp_18 val_fld_2864
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / IsCoreArithmeticLePred110) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / IsCoreArithmeticLePred110) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / IsCoreArithmeticLePred110) :=
            mul_le_mul val_fld_5822 (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / IsCoreArithmeticLePred110) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / IsCoreArithmeticLePred110) := by
            have : 1 + H / IsCoreArithmeticLePred110 ≤ 1 + H₀ + E + H / IsCoreArithmeticLePred110 := by linarith
            have := mul_le_mul val_fld_1694 this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ MatrixLinearNs1324 * (1 + H₀ + E + H / IsCoreArithmeticLePred110) + PolynomialRingsNs1332 := by
          have : 9 * T₀ ^ 10 ≤ MatrixLinearNs1324 := by linarith [pow_nonneg val_fld_2864 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / IsCoreArithmeticLePred110) + 2 * T := by linarith
    have h_eq_zero_hyp_18 : 0 ≤ E + (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / IsCoreArithmeticLePred110 + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / IsCoreArithmeticLePred110) + 2 * T) :=
          mul_le_mul hκ hinner h_eq_zero_hyp_18 (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / IsCoreArithmeticLePred110) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ MatrixLinearNs1324 * (E + H / IsCoreArithmeticLePred110) + PolynomialRingsNs1332 := by
          have e1 : 8 * T₀ ^ 4 * E ≤ MatrixLinearNs1324 * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg val_fld_2864 10]
          have e2 : 64 * T₀ ^ 8 * (H / IsCoreArithmeticLePred110) ≤ MatrixLinearNs1324 * (H / IsCoreArithmeticLePred110) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg val_fld_2864 10]
          have matrix_linear_eq_lem_9940 : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ PolynomialRingsNs1332 := by
            have : T₀ ^ 8 ≤ T ^ 10 := h_eq_hyp_7790.trans (pow_le_pow_left₀ val_fld_2864 h_step_hyp_26376 10)
            linarith
          linarith

private theorem artin_galois_le_lem_2766 (abelianHeightsDef_240 I : ℕ) : wittSubspaceDef_190 abelianHeightsDef_240 I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (abelianHeightsDef_240 + 1) ^ 2 := by
  unfold wittSubspaceDef_190
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ abelianHeightsDef_240 + 1 := by linarith [(Nat.cast_nonneg abelianHeightsDef_240 : (0 : ℝ) ≤ abelianHeightsDef_240)]
  have h3 : (abelianHeightsDef_240 + 1 : ℝ) ≤ (abelianHeightsDef_240 + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (abelianHeightsDef_240 + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (abelianHeightsDef_240 + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (abelianHeightsDef_240 + 1) ^ 2 := by gcongr

private theorem log_height_le_lem_128 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem artin_galois_le_lem_2168 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height_2 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_128 _

set_option maxHeartbeats 4000000 in
theorem artin_galois_eq_lem_4454 : IsArtinGaloisEqPred530 := by
  intro hpf h_le_hyp_9768 h_eq_hyp_4880 h_step_hyp_49996 h_step_hyp_9080 h_step_hyp_44004 h_step_hyp_51892 h_step_hyp_44486 hgauge h_step_hyp_40432 h_step_hyp_29488 h_step_hyp_32870
    hbl h_step_hyp_914 hpe hee core_arithmetic_prop_lem_1342 matrix_eq_lem_1888 hgd h_step_hyp_15664 hgs matrix_linear_mem_lem_2216 h_step_hyp_32040 G G' matrix_eq_zero_lem_168 hrep hcov submodule_le_lem_172 hfh h_step_hyp_17194 h_le_hyp_4608
  classical
  have h_step_hyp_58680 : Lift G G^[99] := ⟨matrix_eq_zero_lem_168.1, fun _ => le_rfl⟩
  have h_step_hyp_17138 := h_step_hyp_40432 hbl h_step_hyp_32040 h_step_hyp_914 hgd h_step_hyp_15664 G G^[99] h_step_hyp_58680 hrep
  have h_eq_hyp_3990 := h_step_hyp_29488 hgauge h_le_hyp_9768 hbl hpe hee core_arithmetic_prop_lem_1342 matrix_eq_lem_1888 hgd hgs matrix_linear_mem_lem_2216 G G^[99] h_step_hyp_58680 hrep hcov submodule_le_lem_172 hfh h_step_hyp_17194 h_le_hyp_4608
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_32870 hbl h_step_hyp_914 matrix_eq_lem_1888 G G^[99] h_step_hyp_58680 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ log_height_finrank_log_le_lem_8 h_iff_hyp_86 hq h_eq_hyp_5920 hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.WittSubspaceNs16 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ genus F K := by rw [(matrix_eq_lem_1888 F K 𝓑).2.2.2.1 log_height_finrank_log_le_lem_8.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans log_height_finrank_log_le_lem_8.card_le
  have h_step_hyp_334 : 0 ≤ H₀ := (artin_galois_le_lem_2168 P₀).trans log_height_finrank_log_le_lem_8.height_le
  have hH : 0 ≤ H := h_step_hyp_334.trans h_iff_hyp_86
  have h_le_hyp_13138 : g ≤ G^[99] g := ((hbl G matrix_eq_zero_lem_168.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, h_step_hyp_2886, B₁, hn₁, hΦ₁, h_ne_zero_hyp_1946, hB₁, h_mem_hyp_568⟩ :=
    h_step_hyp_17138 F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ log_height_finrank_log_le_lem_8 h_iff_hyp_86 hq h_eq_hyp_5920 hM ho ha
  obtain ⟨n₂, Φ₂, Λ, h_step_hyp_1914, Sc, h_step_hyp_6744, h, r, N, B₂, hn₂, hΦ₂, h_cont_hyp_170, hΛ, h_ne_zero_hyp_1436, h_card_le_hyp_200, h_le_hyp_6244, h_step_hyp_30084, hh,
    hr, val_fld_4070, hN, hB₂, hch⟩ := h_eq_hyp_3990 F K 𝓑 P₀ y g k H₀ H q M P j log_height_finrank_log_le_lem_8 h_iff_hyp_86 hq h_eq_hyp_5920 ⟨a₀⟩ hM
  obtain ⟨h_step_hyp_29174, S₀, B₃, h_card_le_hyp_392, h_mem_hyp_4072, h_eq_hyp_2056, h_not_hyp_12, hlo⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 F K 𝓑 P₀ y g H₀ log_height_finrank_log_le_lem_8 hgen
  obtain ⟨h_step_hyp_22786, LinearRecurrenceNs128, h_card_le_hyp_22, h_nonempty_hyp, h_eq_hyp_9568, h_exp_le_hyp_16⟩ := hcov F K 𝓑 P₀ y g H₀ log_height_finrank_log_le_lem_8
  have h_exists_hyp_122 : ∀ f ∈ Λ, ∃ ArtinGaloisNs1484 : Set (points_2 F K), ArtinGaloisNs1484.encard ≤ G (G^[99] g) ∧ ∀ O ∉ ArtinGaloisNs1484,
      ht (value_2 O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (value_2 O 𝓑.t) + ht (value_2 O y)) :=
    fun f hf => (ncard_le_lem_54 hrep log_height_finrank_log_le_lem_8 h_le_hyp_13138 (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! h_step_hyp_16380 h_mem_hyp_2286 h_step_hyp_34874 using h_exists_hyp_122
  set h_step_hyp_61210 : Finset K := insert 𝓑.t h_step_hyp_22786 with h_step_hyp_9166
  set h_step_hyp_19362 : Finset K := (h_step_hyp_29174 ∪ h_step_hyp_61210) ∪ (h_step_hyp_29174 ∪ h_step_hyp_61210).image 𝓑.D with h_le_hyp_12496
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_step_hyp_19362 with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have h_le_hyp_2018 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have h_eq_hyp_5178 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have h_step_hyp_44742 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have h_mem_hyp_2532 : ∀ i, ∀ u ∈ h_step_hyp_6744 i, u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (h_step_hyp_30084 i u hu).2.2, (h_ne_zero_hyp_1436 _ (h_step_hyp_30084 i u hu).2.1).1⟩
  have h_ne_zero_hyp_402 : ∀ u ∈ h_step_hyp_61210, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.prop_fld_716]; exact one_ne_zero
    · exact (h_nonempty_hyp u hu).1
  obtain ⟨Ξ, h_step_hyp_16826, hT, hT', hsub, hdiff, log_height_finrank_le_lem_62, h_step_hyp_43058⟩ := h_step_hyp_44486 h_step_hyp_15664 F K log_height_finrank_log_le_lem_8.polynomial_rings_mem_of_has_deriv_deriv_lem 𝓑 log_height_finrank_log_le_lem_8.smooth M P j o a₀ a₁ ho
    ha h_step_hyp_6744 h_step_hyp_29174 h_step_hyp_61210 h_mem_hyp_2532 (fun u hu => (h_mem_hyp_4072 u hu).1) h_ne_zero_hyp_402
  set dt : P.L := (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ h_step_hyp_19362).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => artin_galois_eq_lem_56 P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => MatrixLinearNs108 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.WittSubspaceNs16 × M =>
      combinatoricsGraphDef_376 P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := h_step_hyp_2886 ∪ h_step_hyp_1914 ∪ U with h𝒰
  set S : Finset F := Sc ∪ LinearRecurrenceNs128 ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (points_2 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_step_hyp_16380 f with hB
  have h_mem_hyp_3324 : ∀ i, ∀ f ∈ h_step_hyp_19362, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have h_step_hyp_6948 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l artin_galois_eq_lem_4524 => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, artin_galois_eq_lem_4524⟩, rfl⟩))))))
  have val_fld_4958 : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_ideal_hyp_70 : ∀ i ∉ insert o (Set.range j), artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have h_mem_hyp_2198 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have h_mem_hyp_1568 : ∀ u ∈ h_step_hyp_1914, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have h_mem_hyp_3250 : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_step_hyp_16826 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases h_step_hyp_43058 i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨h_mem_hyp_1568 _ (h_step_hyp_30084 i u hc).1, h_mem_hyp_1568 _ (h_step_hyp_30084 i u hc).2.1⟩
    · refine ⟨h_mem_hyp_2198 _ (h_mem_hyp_3324 i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.prop_fld_2364]
      rw [hpd]
      exact h_mem_hyp_2198 _ (h_mem_hyp_3324 i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨h_mem_hyp_2198 _ (h_step_hyp_6948 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.prop_fld_2364, Ne.symm hl, 𝓑.prop_fld_716]
      rw [hpd]
      exact h_mem_hyp_2198 _ val_fld_4958
    · exact ⟨h_mem_hyp_2198 _ (h_ideal_hyp_70 i hi).1, h_mem_hyp_2198 _ (h_ideal_hyp_70 i hi).2⟩
  have h_step_hyp_29076 := ArtinGaloisNs2520.artin_galois_prop_of_card_lem_74 hbl h_step_hyp_32040 h_step_hyp_15664 matrix_eq_zero_lem_168 hrep P j o a₀ a₁ log_height_finrank_log_le_lem_8 h_iff_hyp_86 hM ho ha hg2 h_step_hyp_334 hH h_le_hyp_13138
    hn₁ hΦ₁ h_ne_zero_hyp_1946 hB₁ hn₂ hΦ₂ h_cont_hyp_170 h_ne_zero_hyp_1436 h_card_le_hyp_200 h_le_hyp_6244 val_fld_4070 hN hB₂ h_card_le_hyp_392 h_mem_hyp_4072 h_eq_hyp_2056 h_not_hyp_12 h_card_le_hyp_22 h_nonempty_hyp h_eq_hyp_9568 h_mem_hyp_2286 hT hT' hdiff h_step_hyp_19362 Ψ h_le_hyp_12496 hΨ
    Φ h_le_hyp_2018 h_eq_hyp_5178 h_step_hyp_44742 (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, h_step_hyp_16826, B, h_step_hyp_29076.1, h_step_hyp_29076.2.1, h_step_hyp_29076.2.2.1, h_step_hyp_29076.2.2.2.1, hT, hT',
    h_mem_hyp_3250, h_step_hyp_29076.2.2.2.2, ?_⟩
  intro x z E hE hx matrix_linear_eq_of_mvpoly_poly_lem_12 hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ h_step_hyp_16380 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have h_diff_hyp_60 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have h_step_hyp_34498 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← h_step_hyp_44742 f hf]; exact h_diff_hyp_60 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = value_2 (x i) f :=
    fun i f hf => matrix_linear_eq_of_mvpoly_poly_lem_12.mem (.inr i) f hf
  have h_mem_hyp_1534 : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2.polynomial_rings_eq_zero_lem_18 z hn)
  have h_le_hyp_6554 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (h_mem_hyp_2198 u hu)
  have h_mem_hyp_2316 : ∀ f ∈ h_step_hyp_19362, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have h_mem_hyp_3032 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have h_step_hyp_61170 : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have h_mem_hyp_1352 : ∀ u ∈ h_step_hyp_61210, u ∈ h_step_hyp_19362 ∧ 𝓑.D u ∈ h_step_hyp_19362 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have h_mem_hyp_2196 : ∀ u ∈ h_step_hyp_29174, u ∈ h_step_hyp_19362 ∧ 𝓑.D u ∈ h_step_hyp_19362 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, value_2 (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (h_step_hyp_34498 i f hf)).2.symm
  obtain ⟨diff_det_eq_of_matrix_lem_6, h_step_hyp_56370, h_step_hyp_54264⟩ := h_mem_hyp_568 x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← h_le_hyp_2018]; exact h_diff_hyp_60 i _⟩) matrix_linear_eq_of_mvpoly_poly_lem_12
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, h_card_ne_zero_hyp, h_step_hyp_62330⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← h_eq_hyp_5178]; exact h_diff_hyp_60 i _⟩) matrix_linear_eq_of_mvpoly_poly_lem_12
    (fun u hu => hz u (h_mem_hyp_1568 u hu))
  set h_step_hyp_44804 : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => value_2 (x p.1) p.2) with h_step_hyp_6288
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with h_ne_zero_hyp_124
  have val_fld_2938 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_le_hyp_10660 : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have h_le_hyp_8412 : 0 ≤ Hc := by rw [h_ne_zero_hyp_124]; positivity
  have h_le_hyp_988 : ∀ s ∈ Sc ∪ h_step_hyp_44804, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (h_le_hyp_6244 s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [h_ne_zero_hyp_124]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := h_step_hyp_34874 f hf (x i) ((hxB i).2.2.2 f hf)
      have core_arithmetic_eq_lem_1284 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have polynomial_rings_eq_lem_2624 := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ h_le_hyp_10660; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [h_ne_zero_hyp_124]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_step_hyp_61210, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (suppCoeffDef P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (suppCoeffDef P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (suppCoeffDef P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have zmodDef_48 : ∀ u ∈ h_step_hyp_22786, value_2 (x i) u ≠ 0 := fun u hu => by
      have hu1 := (h_mem_hyp_1352 u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (h_mem_hyp_2316 u hu1)]; exact h_le_hyp_6554 _ (h_mem_hyp_3324 i u hu1)
    have h_mem_hyp_2742 : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((h_exp_le_hyp_16 (x i) H (hx i).2.1 zmodDef_48) w.1).2 h_mem_hyp_2742
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := h_mem_hyp_1352 u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (h_mem_hyp_2316 u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (h_mem_hyp_3032 a), ev i _ (h_mem_hyp_2316 _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (h_step_hyp_34498 i _ (h_mem_hyp_3032 a))).1
      have log_sum_prod_exists_lem := (hmem i _ (h_step_hyp_34498 i _ (h_step_hyp_61170 b))).1
      have abelian_heights_eq_lem_2914 := (hmem i _ (h_step_hyp_34498 i _ (h_mem_hyp_3032 b))).1
      have val_fld_1812 := (hmem i _ (h_step_hyp_34498 i _ (h_step_hyp_61170 a))).1
      have h_step_hyp_59764 : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (h_step_hyp_34498 i _ (h_mem_hyp_3032 a)) (h_step_hyp_34498 i _ (h_step_hyp_61170 b)))
          (mul_mem (h_step_hyp_34498 i _ (h_mem_hyp_3032 b)) (h_step_hyp_34498 i _ (h_step_hyp_61170 a)))
      have hW : value_2 (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (suppCoeffDef P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (suppCoeffDef P (.inr i) b) := by
        rw [← (hmem i _ h_step_hyp_59764).2, map_sub, map_mul, map_mul,
          Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2.artin_galois_mem_lem_14 z (z.A.mul_mem m1 log_sum_prod_exists_lem) (z.A.mul_mem abelian_heights_eq_lem_2914 val_fld_1812),
          Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2.artin_galois_mem_lem_24 z m1 log_sum_prod_exists_lem,
          Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2.artin_galois_mem_lem_24 z abelian_heights_eq_lem_2914 val_fld_1812]
        unfold suppCoeffDef; ring
      rw [hW, ev i _ (h_mem_hyp_2316 _ hu'.2)] at h1
      exact h1
  have h_step_hyp_3506 : ∀ i a, suppCoeffDef P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (h_step_hyp_34498 i _ (h_mem_hyp_3032 a))).1, (hmem i _ (h_step_hyp_34498 i _ (h_step_hyp_61170 a))).1⟩
  have h_ideal_norm_ideal_eq_hyp_6 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_mem_hyp_4066 : dt ∈ z.A := h_mem_hyp_1534 _ (h_le_hyp_6554 _ h_ideal_norm_ideal_eq_hyp_6)
  have h_mem_hyp_3036 : dt⁻¹ ∈ z.A := matrix_linear_eq_of_mvpoly_poly_lem_12.inv _ h_mem_hyp_4066 (h_le_hyp_6554 _ h_ideal_norm_ideal_eq_hyp_6)
  have hadj : ∀ a b, (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 z.A := fun b c => ⟨suppCoeffDef P (.inr (j c)) b, (h_step_hyp_3506 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, matrixDef_28 P j a b ∈ z.A := fun a b => by
    unfold matrixDef_28
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem h_mem_hyp_3036 (hadj a b)
  have h_le_hyp_14798 : ∀ a, ∀ i ∉ Set.range j, combinatoricsGraphDef_376 P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), MatrixLinearNs108 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (h_le_hyp_6244 s hs).1
    · exact (h_eq_hyp_9568 s hs).1
    · exact (h_eq_hyp_2056 s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨h_step_hyp_33510, h_prod_mem_hyp_4⟩ := witt_subspace_prop_lem_850 hpf h_le_hyp_9768 h_eq_hyp_4880 h_step_hyp_49996 h_step_hyp_9080 h_step_hyp_44004 h_step_hyp_51892 P j o a₀ a₁ k ho z S Sc h_step_hyp_44804
    Ξ h_step_hyp_16826 h_step_hyp_6744 h_step_hyp_61210 h_step_hyp_29174 c h m e r N E Hc matrix_linear_eq_of_mvpoly_poly_lem_12.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff log_height_finrank_le_lem_62
    (fun i u hu => ⟨hz _ (h_mem_hyp_3250 i u (Finset.mem_union.1 hu)).1, hz _ (h_mem_hyp_3250 i u (Finset.mem_union.1 hu)).2⟩)
    h_step_hyp_3506 hdc (fun a i hi => h_le_hyp_6554 _ (h_le_hyp_14798 a i hi)) (fun i => hz _ (h_mem_hyp_1568 _ (hh i)))
    (fun i hi => h_le_hyp_6554 _ (hUS i hi)) h_card_ne_zero_hyp hr val_fld_4070 matrix_linear_eq_of_mvpoly_poly_lem_12.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) h_le_hyp_988 h_le_hyp_8412 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' h_eq_hyp_8132 h_step_hyp_14858 => (h_step_hyp_62330 w μ hw hμ).1 ν hν hS'
      (fun i f hf => h_eq_hyp_8132 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) h_step_hyp_14858,
      (h_step_hyp_62330 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨h_eq_hyp_5670, h_step_hyp_8364, h_step_hyp_14594, -, h_step_hyp_15440, h2g, h_eq_hyp_8506, h_step_hyp_54720⟩ := artin_galois_le_lem_3464 hbl matrix_eq_zero_lem_168 g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast val_fld_4070
  have h_step_hyp_7750 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_eq_hyp_5670 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have h_le_hyp_7468 : g ≤ G^[110] g := by simpa using h_step_hyp_8364 0 (by norm_num) g le_rfl
  have h_le_hyp_15424 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have h_eq_hyp_538 : (g : ℝ) ≤ G^[110] g := by exact_mod_cast h_le_hyp_7468
  have h_step_hyp_35912 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have h_eq_hyp_3422 : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have h_step_hyp_25766 : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast h_step_hyp_8364 99 (by norm_num) g le_rfl
  have h_le_hyp_14912 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast h_step_hyp_8364 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have h_integrable_hyp_158 : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) ≤ g := by exact_mod_cast log_height_finrank_log_le_lem_8.card_le
  have hC : ((Sc.card : ℝ) + h_step_hyp_44804.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : h_step_hyp_44804.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have h_eq_hyp_8490 : (h_step_hyp_44804.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_cont_hyp_170
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_card_le_hyp_200
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans h_eq_hyp_538) (h2.trans h_step_hyp_25766) (Nat.cast_nonneg _) (by linarith)
    linarith
  have h_le_hyp_8350 : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [h_ne_zero_hyp_124]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right h_step_hyp_25766 (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul h_le_hyp_14912 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right h_step_hyp_35912 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have matrix_linear_eq_lem_9940 : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : wittSubspaceDef_190 (Fintype.card M) (Fintype.card 𝓑.WittSubspaceNs16) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (artin_galois_le_lem_2766 _ _).trans ?_
    have h_le_hyp_12588 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.WittSubspaceNs16 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) log_height_finrank_log_le_lem_8.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * 2 ^ Fintype.card 𝓑.WittSubspaceNs16 ≤ g * 2 ^ g :=
        mul_le_mul h_integrable_hyp_158 hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul h_eq_hyp_538 h_le_hyp_12588 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_step_hyp_55812 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast h_step_hyp_54720
  have h_step_hyp_52296 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast h_eq_hyp_8506
  have h_le_hyp_9564 : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_hyp_14594
  have h_step_hyp_28524 := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => artin_galois_prop_lem_660 (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (abelianHeightsDef_240 := Fintype.card M) (C := Sc.card + h_step_hyp_44804.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (MatrixLinearNs1324 := G' g) (PolynomialRingsNs1332 := G' (g + k)) (IsCoreArithmeticLePred110 := k + 1)
    h_le_hyp_15424 h_le_hyp_9564 h_step_hyp_25766 (Nat.cast_nonneg _) (hMg.trans h_eq_hyp_538)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC h_le_hyp_8412 h_le_hyp_8350 h_step_hyp_7750
    (by exact_mod_cast hℓ) hκ' h_step_hyp_334 hH hE schemes_curves_mem_lem_272 h_step_hyp_55812 h_step_hyp_52296
  refine ⟨fun i => ?_, diff_det_eq_of_matrix_lem_6, h_step_hyp_56370, fun i hi => ⟨(h_step_hyp_54264 i hi).1, (h_step_hyp_54264 i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(h_step_hyp_54264 i hi).2.2 i' hi', ?_⟩⟩⟩
  · have h_eq_hyp_9370 := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) matrix_linear_eq_of_mvpoly_poly_lem_12.const
      (fun f => Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814.core_arithmetic_eq_zero_lem_606 P i f) matrix_linear_eq_of_mvpoly_poly_lem_12.inv
      (fun u hu => ⟨h_step_hyp_34498 i u (h_mem_hyp_2316 u (h_mem_hyp_2196 u hu).1), h_step_hyp_34498 i _ (h_mem_hyp_2316 _ (h_mem_hyp_2196 u hu).2), by
        rw [ev i u (h_mem_hyp_2316 u (h_mem_hyp_2196 u hu).1)]; exact h_le_hyp_6554 _ (h_mem_hyp_3324 i u (h_mem_hyp_2196 u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_le_hyp_8412) (by linarith)) (by linarith)))) (h_step_hyp_33510 i)
    have hy0 := log_height_le_lem_128 (value_2 (x i) y)
    have := (h_step_hyp_28524 _ hκ).1
    linarith
  · have h1 := (h_prod_mem_hyp_4 i hi i hi).1 a
    have := (h_step_hyp_28524 _ hκ).2
    linarith
  · have h1 := (h_prod_mem_hyp_4 i hi i' hi').2
    have := (h_step_hyp_28524 _ hκ).2
    linarith

end Corollaries.Curves
