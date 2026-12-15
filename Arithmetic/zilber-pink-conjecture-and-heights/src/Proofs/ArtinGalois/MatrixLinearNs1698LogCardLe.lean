import Proofs.ArtinGalois.MatrixLinearNs1698CoreArithmeticInj
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem log_card_le_lem_164 {E q h h₁ A W n : ℝ} (CoreArithmeticNs3744 : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (CoreArithmeticNs2152 : 0 ≤ W) (n0 : 0 ≤ n)
    (coreArithmeticDef_1968 : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : CardStruct) (wt : CoreArithmeticNs3752) (gc : IsComplexAnalyticExistsPred40) {M c2 : ℕ} (M0 : 0 < M) (h_dvd_hyp_98 : 8 ∣ M)
    (ih : ∀ a < g, IsCoreArithmeticExistsPred458 a r M (fun _ _ _ => True) ∧ IsMatrixLinearExistsPred524 a M)
    (d2 : ∀ (X : ℝ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, 2 ≤ X →
      PolynomialRingsNs1702 M T k y → CoreArithmeticStruct472 X T → ∃ g₀ < g, ∃ (T₀ : ArtinGaloisNs1088 (g₀ + r)) (val_fld_1400 : Sub r) (k₀ : AlgClosureLoc10) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ PolynomialRingsNs1702 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      PolynomialRingsNs2078 val_fld_1400 ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_step_hyp_18052 𝔲 (Y : ℝ), PolynomialRingsNs2078 𝔲 → σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' →
      F.ArtinGaloisNs4 (absDef_574 g₀ r) (OptimalSubvarieties.co M) σ T₀ h_step_hyp_18052 → IsCoreArithmeticExistsPred424 (𝔲 ⊔ val_fld_1400) Y h_step_hyp_18052 T₀ → IsCoreArithmeticExistsPred424 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs2078 𝔲 → PolynomialRingsNs1702 M T k y →
      PolynomialRingsNs1702 M T' k y' → CoreArithmeticStruct472 A T' →
      ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := sum_exists_lem_152 c0 g
  obtain ⟨q, hq⟩ := sum_exists_lem_152 (fun a => Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2) g
  have pE := CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.pow c2
  have matrix_linear_eq_lem_7568 := (((((CoreArithmeticInjNs2.const q).add CoreArithmeticInjNs2.mvpoly_poly_eq_lem).pow 2).mul (pE.pow 4)).mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).pow c1
  obtain ⟨c, hc⟩ := ((CoreArithmeticInjNs2.mvpoly_poly_eq_lem.add ((pE.pow 3).mul matrix_linear_eq_lem_7568)).add (CoreArithmeticInjNs2.const M)).add ((CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.add matrix_linear_eq_lem_7568).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' IsConvexMeasureLePred102 => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have CoreArithmeticNs3744 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have MatrixLinearNs2338 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ CoreArithmeticNs3744)))
  have hn := fun h₁ n => log_card_le_lem_164 (h₁ := h₁) (n := n) CoreArithmeticNs3744 q0 (log_height_le_lem_88 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans MatrixLinearNs2338) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc MatrixLinearNs2338 hn
  have CoreArithmeticNs2152 : 0 ≤ A' ^ c1 := by positivity
  have CoreArithmeticNs1616 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have CoreArithmeticNs3740 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have sumDef_200 := div_nonneg (log_height_le_lem_88 y) (zero_le_two.trans A2)
  refine combinatorics_graph_le_lem_994 (log_val_eq_lem wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (abs_eq_lem_1320 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({MatrixLinearNs1842.hasDerivDef_8 M} ∪ Set.range (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := artin_galois_mem_lem_1034 le
  have := sum_exists_of_lin_indep_lem (IntermediateField.adjoin ℚ ({MatrixLinearNs1842.hasDerivDef_8 M} ∪ Set.range (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))))
  obtain ⟨a, complex_analytic_eq_lem_432, T₀, val_fld_1400, k₀, _, y₀, h_le_hyp_12506, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({MatrixLinearNs1842.hasDerivDef_8 M} ∪ Set.range (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))))
    (fun i => ⟨IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ IsConvexMeasureLePred102
  obtain ⟨S, hS, idealDef_180⟩ := card_le_of_mvpoly_poly_lem_20 h_le_hyp_12506 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (artin_galois_le_of_card_lem_20 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans CoreArithmeticNs3744))
  have lin_indep_exists_lem : ∀ {O σ}, ArtinGaloisNs1728 O σ → O.valuation (M : ℂ) = 1 → (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) →
      σ.symm (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M ∧ ∀ i, σ.symm (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') i) = IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i := fun i v e =>
    ⟨artin_galois_eq_of_val_lem (artin_galois_eq_lem_440 i) M0 h_dvd_hyp_98 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine combinatorics_graph_le_lem_994 (card_prop_of_prime_val_lem wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, ArtinGaloisNs1728 O σ ∧
      (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => abs_eq_lem_1320 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := log_height_le_lem_88 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := lin_indep_exists_lem i₂ v₂ e₂
    obtain ⟨h_step_hyp_18052, -, -, val_lt_lem_128⟩ := gc a r M M0 (ih a complex_analytic_eq_lem_432).2 σ₂.symm (artin_galois_eq_lem_3138 M0 z₂) T₀ h₀.1
    have mvpoly_poly_eq_lem_1066 : ∀ i, IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M h_step_hyp_18052) i = σ₂.symm (y₀ i) := fun i => by rw [artin_galois_eq_lem_1958 val_lt_lem_128.2.2, combinatorics_graph_eq_lem_6242, h₀.2.2]
    obtain ⟨K, artinGaloisDef_710, h_step_hyp_62784, abelianHeightsDef_568, injDef_44⟩ := linear_recurrence_eq_lem_6 k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨idealDef_180 σ fun a ha => hσ a (le ha), idealDef_180 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := artin_galois_mem_lem_616 σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := sum_exists_of_lin_indep_lem K
    obtain ⟨B, hB⟩ := hc0 a complex_analytic_eq_lem_432 A' MatrixLinearNs2338
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a complex_analytic_eq_lem_432.le)
    rcases (hB (𝔲 ⊔ val_fld_1400) h_step_hyp_18052 T₀ K (fun i => ⟨_, injDef_44 (.inr i)⟩) (fun i => ⟨_, injDef_44 (.inl i)⟩) (artin_galois_eq_lem_4930 hu hu₁)
      ⟨val_lt_lem_128.2.1, h_step_hyp_62784 hT.2.1, fun i => (mvpoly_poly_eq_lem_1066 i).symm⟩ ⟨h₀.1, h_step_hyp_62784 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine combinatorics_graph_le_lem_994 (((wt k).2.2.2 K _ _ (S.card * S.card) h_step_hyp_62784).2 (abelianHeightsDef_568.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [mvpoly_poly_eq_lem_1066, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact artin_galois_le_of_card_lem_20 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a complex_analytic_eq_lem_432.le)
    · refine absurd (inj_sum_prod_exists_lem (tr σ₂.symm T h_step_hyp_18052 𝔲 _ hu z₂ ⟨hT'.1, hT.1, artin_galois_iff_lem_850 ?_⟩ val_lt_lem_128 (inj_sum_prod_exists_lem n up)) ?_) nb
      · rw [combinatorics_graph_eq_lem_6242]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, idealDef_180 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := artin_galois_eq_lem_3514 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(lin_indep_exists_lem i v e).1.trans (lin_indep_exists_lem i₁ v₁ e₁).1.symm, ((lin_indep_exists_lem i v e).2 j).trans ((lin_indep_exists_lem i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem abelian_heights_eq_lem_264 (h0 : CardStruct) : MatrixLinearNs1842.IsAbelianHeightsEqPred232 := by
  intro lw wt gc good d1 d2 IsCoreArithmeticEqPred2272 matrix_linear_exists_lem_470 g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (lw g) (matrix_linear_eq_lem_3854 (d2 g) (IsCoreArithmeticEqPred2272 g))) (abs_exists_lem_100 _ g fun a ha => matrix_linear_eq_lem_3854 (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, IsCoreArithmeticEqPred2272⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.galois_mem_lem_4⟩) d2
  obtain ⟨IsCoreArithmeticLtPred24, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272 r
  obtain ⟨cd, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((CoreArithmeticInjNs2.const q).add CoreArithmeticInjNs2.mvpoly_poly_eq_lem).mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6
  obtain ⟨c, hc⟩ := ((p1.pow IsCoreArithmeticLtPred24).add (p1.pow cd)).add (((p1.pow cd).add CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have MatrixLinearNs2338 : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272 _ MatrixLinearNs2338
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have CoreArithmeticNs1616 : 0 ≤ (((q : ℝ) + 1) * A) ^ IsCoreArithmeticLtPred24 := by positivity
  have CoreArithmeticNs3740 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have MatrixLinearNs1676 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have sumDef_200 := log_height_le_lem_88 y
  rcases matrix_linear_exists_lem_470 _ MatrixLinearNs2338 T' k y' hT' with w | IsConvexMeasureLePred102
  · have key : ∀ Q : ValuationSubring ℂ → Prop, ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧
        IsValExistsPred86 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ IsCoreArithmeticLtPred24) →
        ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      abs_eq_lem_1320 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt h w fun O _ x =>
        (em (IsValExistsPred86 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (artin_galois_le_of_card_lem_20 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans MatrixLinearNs2338)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := IsCoreArithmeticEqPred2272 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => combinatorics_graph_le_lem_994 (key (fun _ => True) (combinatorics_graph_le_lem_994 h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => inj_sum_prod_exists_lem h (by linarith),
      r2.imp (key _) fun h => artin_galois_eq_lem_10584 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (artin_galois_eq_lem_314 IsConvexMeasureLePred102 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => combinatorics_graph_le_lem_994 h (fun _ x => x.1) ?_) fun h => inj_sum_prod_exists_lem h (by linarith),
      .inr (artin_galois_eq_lem_10584 (d1 _ 𝔲 hu T' hT'.1 IsConvexMeasureLePred102) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left sumDef_200 (by linarith : 0 < A) (le_add_of_nonneg_left CoreArithmeticNs3740)
    linarith
end OptimalSubvarieties.MatrixLinearNs1698
