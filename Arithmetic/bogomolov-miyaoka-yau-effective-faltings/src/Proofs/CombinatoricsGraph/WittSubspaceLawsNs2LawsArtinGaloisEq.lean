import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace CombinatoricsGraphLawsNs

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
theorem artin_galois_eq_zero_lem_4 (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  have h : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [Place.nat_deg_exists_lem, P.R.zero_mem, h]

omit [MatrixLinearNs232 k F] in
theorem sum_mem_lem_1812 {P : Place k F} {m n : ℤ} {a : F} (h : P.suppSumProdDef n a) (hmn : m ≤ n) : P.suppSumProdDef m a :=
  h.imp_right fun h => hmn.trans h

theorem matrix_linear_eq_lem_9004 (L : LinearRecurrenceNs64) {P : Place k F} {n : ℤ} {a : F} (h : P.suppSumProdDef n a) : P.suppSumProdDef n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.val_eq_lem_308 k F P _ _ (by simp) ha, L.val_fld_270 k F P (-1) (by norm_num)]
  simpa using h

theorem matrix_linear_eq_lem_4472 (L : LinearRecurrenceNs64) {P : Place k F} {n : ℤ} {a b : F} (ha : P.suppSumProdDef n a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]; exact L.artinGaloisDef_482 k F P n a (-b) ha (matrix_linear_eq_lem_9004 L hb)

theorem artin_galois_eq_lem_1500 (L : LinearRecurrenceNs64) (P : Place k F) (c : k) : P.suppSumProdDef 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.val_fld_270 k F P c hc]

theorem matrix_linear_eq_lem_226 (L : LinearRecurrenceNs64) {P : Place k F} {a : F} {c : k}
    (h : P.suppSumProdDef 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.suppSumProdDef 0 a := by
    have := L.artinGaloisDef_482 k F P 0 _ _ (sum_mem_lem_1812 h (by norm_num)) (artin_galois_eq_lem_1500 L P c)
    simpa using this
  have h2 := matrix_linear_eq_lem_4472 L h (L.val_fld_4816 k F P a h0)
  by_contra coeff_ne_zero_of_val_lem
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.val_fld_270 k F P _ hd] at h2; norm_num at h2

theorem artin_galois_eq_lem_9850 (L : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : a ≠ 0) : P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := L.val_eq_lem_308 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.nat_deg_exists_lem (1 : F) = 0 := by simpa using L.val_fld_270 k F P 1 one_ne_zero
  omega

theorem combinatorics_graph_ne_zero_lem_152 (L : LinearRecurrenceNs64) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.val_fld_2444 k F t ht
  intro h0
  have e := L.val_fld_2134 k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem combinatorics_graph_ne_lem_50 (L : LinearRecurrenceNs64) {P : Place k F} {t : F} (ht : P.nat_deg_exists_lem t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [artin_galois_eq_zero_lem_4] at ht
  · rw [L.val_fld_270 k F P c hc] at ht; norm_num at ht

theorem combinatorics_graph_eq_zero_lem_322 (L : LinearRecurrenceNs64) (P : Place k F) {t : F} (ht : P.nat_deg_exists_lem t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.mvpoly_poly_tot_deg_exists_lem t i 1 = 0 := by
  have h := (L.val_fld_2580 k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem sum_eq_lem_20 (L : LinearRecurrenceNs64) (Φ : Frame k F) (P : Place k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.nat_deg_exists_lem (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : MatrixLinearNs232 k F).val_fld_5046
  set w := Φ.x - algebraMap k F c with h_step_hyp_24272
  have h_le_hyp_2874 : Φ.D w = 1 := by simp [h_step_hyp_24272, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at h_le_hyp_2874; simp at h_le_hyp_2874
  obtain ⟨t, ht⟩ := L.val_fld_3306 k F P
  rw [L.val_fld_2682 k F Φ P t ht, neg_ne_zero]
  intro h_step_hyp_24056
  have h_step_hyp_19442 := combinatorics_graph_ne_zero_lem_152 L Φ (combinatorics_graph_ne_lem_50 L ht)
  have c1 := (L.val_fld_4136 k F P t (Φ.D t) ht h_step_hyp_19442).2
  rw [h_step_hyp_24056] at c1
  have c2 := (L.val_fld_4136 k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.val_fld_568 k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [h_le_hyp_2874, h_step_hyp_24056, hw, combinatorics_graph_eq_zero_lem_322 L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have matrix_linear_eq_zero_lem_1192 : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 matrix_linear_eq_zero_lem_1192) c2 hE.symm

end Key

theorem artin_galois_exists_lem_6 (T : Finset ArtinGaloisStruct462) : ∃ m : ℤ, (m : ArtinGaloisStruct462) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : ArtinGaloisStruct462))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem polynomial_rings_iff_lem_8 (β : ArtinGaloisStruct462) : β ∈ ((minpoly ℚ β).aroots ArtinGaloisStruct462).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem core_arithmetic_ne_zero_of_prod_lem {β a : ArtinGaloisStruct462} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots ArtinGaloisStruct462).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := ArtinGaloisStruct462) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ ArtinGaloisStruct462).injective (by simpa using this)

theorem combinatorics_graph_mem_lem_160 {β a : ArtinGaloisStruct462} (F : Type) [Field F] [Algebra F ArtinGaloisStruct462] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462)
    (ha : a ∈ ((minpoly ℚ β).aroots ArtinGaloisStruct462).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots ArtinGaloisStruct462).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end CombinatoricsGraphLawsNs

theorem CombinatoricsGraphLawsNs : IsWittSubspaceEqPred852 := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, deriv_card_coeff_prop_lem, hzρ⟩ : ∃ z : K, (∀ c : ArtinGaloisStruct462, z ≠ algebraMap ArtinGaloisStruct462 K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have core_arithmetic_eq_lem_7230 : ∀ i, C.z i ∈ (⊥ : IntermediateField ArtinGaloisStruct462 K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField ArtinGaloisStruct462 K) ≤ ⊥ := by
      rw [← C.CombinatoricsGraphNs350.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact core_arithmetic_eq_lem_7230 i)
    obtain ⟨x, hx, _⟩ := (inferInstance : MatrixLinearNs232 ArtinGaloisStruct462 K).prime_spectrum_abs_mem_lem
    have hm : x ∈ (⊥ : IntermediateField ArtinGaloisStruct462 K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨CoreArithmeticNs646, hD0⟩ := L.val_fld_2444 ArtinGaloisStruct462 K z deriv_card_coeff_prop_lem
  let h_step_hyp_15704 : Frame ArtinGaloisStruct462 K := ⟨z, CoreArithmeticNs646, hD0⟩
  obtain ⟨lam, val_fld_4140⟩ := CombinatoricsGraphLawsNs.artin_galois_exists_lem_6 (h_step_hyp_15704.K.support.image fun P => P.val z)
  obtain ⟨w, h_step_hyp_24272⟩ : ∃ w : K, w = z - algebraMap ArtinGaloisStruct462 K (lam : ArtinGaloisStruct462) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => deriv_card_coeff_prop_lem lam (sub_eq_zero.mp (h_step_hyp_24272 ▸ h))
  have h_step_hyp_59630 : ∀ P : Place ArtinGaloisStruct462 K, P.suppSumProdDef (-1) w⁻¹ := by
    intro P
    right
    rw [CombinatoricsGraphLawsNs.artin_galois_eq_lem_9850 L P hw0]
    by_contra h
    have h2 : 2 ≤ P.nat_deg_exists_lem w := by omega
    have hK := CombinatoricsGraphLawsNs.sum_eq_lem_20 L h_step_hyp_15704 P (lam : ArtinGaloisStruct462) h2 (by rw [h_step_hyp_24272])
    apply val_fld_4140
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, CombinatoricsGraphLawsNs.matrix_linear_eq_lem_226 L (Or.inr ?_)⟩
    rw [← h_step_hyp_24272]; omega
  have h_step_hyp_18652 : ∀ c : ArtinGaloisStruct462, w⁻¹ ≠ algebraMap ArtinGaloisStruct462 K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply deriv_card_coeff_prop_lem (c⁻¹ + lam)
    have e : w = algebraMap ArtinGaloisStruct462 K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, h_step_hyp_24272]; ring
  obtain ⟨D1, hD1⟩ := L.val_fld_2444 ArtinGaloisStruct462 K w⁻¹ h_step_hyp_18652
  let h_mem_hyp_1050 : Frame ArtinGaloisStruct462 K := ⟨w⁻¹, D1, hD1⟩
  let T := h_mem_hyp_1050.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, h_eq_hyp_9392⟩ := CombinatoricsGraphLawsNs.artin_galois_exists_lem_6 (T.image Neg.neg)
  let x : K := algebraMap ArtinGaloisStruct462 K (mu : ArtinGaloisStruct462) + w⁻¹
  have h_coeff_ne_zero_hyp_14 : D1 x = 1 := by simp [x, hD1]
  let X : Frame ArtinGaloisStruct462 K := ⟨x, D1, h_coeff_ne_zero_hyp_14⟩
  let B := T.image fun t => (mu : ArtinGaloisStruct462) + t
  let S : Finset ArtinGaloisStruct462 := B.biUnion (fun β => ((minpoly ℚ β).aroots ArtinGaloisStruct462).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_step_hyp_41164⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine CombinatoricsGraphLawsNs.core_arithmetic_ne_zero_of_prod_lem ?_ h_step_hyp_41164
      intro h0
      exact h_eq_hyp_9392 (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have h_step_hyp_33968 : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_step_hyp_41164⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, CombinatoricsGraphLawsNs.combinatorics_graph_mem_lem_160 F γ h_step_hyp_41164⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset ArtinGaloisStruct462).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → ArtinGaloisStruct462 := fun i => (S.equivFin.symm i : ArtinGaloisStruct462)
  have h_inj_hyp_310 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have h_le_hyp_6578 : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have h_nat_deg_hyp_62 : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, deg_ne_lem X + S.card, b,
    ⟨⟨h_inj_hyp_310, hS2, ?_, ?_⟩, ⟨h_inj_hyp_310, fun i => hS0 _ (h_le_hyp_6578 i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy h_step_hyp_17542
    refine h_nat_deg_hyp_62 _ ?_
    have h1 : y.suppSumProdDef 0 w⁻¹ := by
      have := CombinatoricsGraphLawsNs.matrix_linear_eq_lem_4472 L hy (CombinatoricsGraphLawsNs.artin_galois_eq_lem_1500 L y (mu : ArtinGaloisStruct462))
      simpa [X, x] using this
    have core_arithmetic_eq_lem_15176 : y.val X.x = (mu : ArtinGaloisStruct462) + y.val w⁻¹ := by
      apply CombinatoricsGraphLawsNs.matrix_linear_eq_lem_226 L
      have := L.val_fld_4816 ArtinGaloisStruct462 K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr h_step_hyp_17542, rfl⟩
    rw [core_arithmetic_eq_lem_15176]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, CombinatoricsGraphLawsNs.polynomial_rings_iff_lem_8 _⟩)
  · intro y
    exact L.artinGaloisDef_482 ArtinGaloisStruct462 K y (-1) _ _
      (CombinatoricsGraphLawsNs.sum_mem_lem_1812 (CombinatoricsGraphLawsNs.artin_galois_eq_lem_1500 L y _) (by norm_num)) (h_step_hyp_59630 y)
  · intro γ i
    obtain ⟨j, hj⟩ := h_nat_deg_hyp_62 _ (h_step_hyp_33968 γ _ (h_le_hyp_6578 i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, h_step_hyp_24272, map_add, map_sub, map_inv₀, hzρ]

end Arithmetic2.Parshin.WittSubspaceLawsNs2
