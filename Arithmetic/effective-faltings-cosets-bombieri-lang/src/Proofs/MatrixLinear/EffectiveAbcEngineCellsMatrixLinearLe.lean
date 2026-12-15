import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open scoped BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 MatrixLinearNs1280 InjSurjStruct artinGaloisDef_1574)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 matrixLinearDef_1512 IsSubmoduleAbsLePred6 IsSubmodulePrimeAbsLePred wittSubspaceDef_564)

section CMFieldProperties
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem matrix_linear_le_lem_1322 (f : CoreArithmeticNs2806 ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (convexMeasureDef_214 w ws T θ).eval f := by
  intro v core_arithmetic_eq_lem_15176
  unfold convexMeasureDef_214 ArtinGaloisJoinNs.coreArithmeticDef_30
  induction ws with
  | nil =>
    rw [List.mem_singleton] at core_arithmetic_eq_lem_15176
    subst core_arithmetic_eq_lem_15176
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, ArtinGaloisJoinNs.eval]
    rcases List.mem_cons.1 core_arithmetic_eq_lem_15176 with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem matrix_linear_prop_lem_2148 (q : CoreArithmeticNs2806 ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (convexMeasureDef_214 w ws T θ).CoreArithmeticNs186 q := by
  unfold convexMeasureDef_214 ArtinGaloisJoinNs.coreArithmeticDef_30
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, ArtinGaloisJoinNs.CoreArithmeticNs186]
    exact ⟨h u, ih⟩
end CMFieldProperties

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem matrix_linear_le_of_prime_lem_8 [Fact p.Prime] {N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : Type} (G : MatrixLinearNs1280 N κ)
    (f : N.toCoreArithmeticNs170.matrixLinearDef_1282) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 f ≤ G.core_arithmetic_prop_lem_12 s' := by
  classical
  refine G.matrix_linear_le_lem_1798 fun t ht => ?_
  have witt_subspace_eq_zero_lem_174 : G.card_abs_prod_le_lem s'ᶜ * f * G.π t = 0 := by
    simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra coeff_ne_zero_of_val_lem
      exact hu (h u t ht coeff_ne_zero_of_val_lem)
    · simp
  have hsplit : f * G.π t = G.card_abs_prod_le_lem s' * (f * G.π t) := by
    have h1 : G.card_abs_prod_le_lem s' + G.card_abs_prod_le_lem s'ᶜ = 1 := by
      rw [← G.matrix_linear_lt_of_disjoint_lem disjoint_compl_right, Set.union_compl_self, G.disjoint_eq_lem_24]
    calc f * G.π t = (G.card_abs_prod_le_lem s' + G.card_abs_prod_le_lem s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.card_abs_prod_le_lem s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.card_abs_prod_le_lem s'ᶜ), witt_subspace_eq_zero_lem_174, add_zero]
  change (Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem {t}) ⊤).matrixLinearDef_58 f ≤ Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem s') ⊤
  rw [← Sub.matrix_linear_eq_lem_2128, G.supp_eq_lem_60, hsplit, Sub.matrix_linear_eq_lem_2128]
  exact Sub.core_arithmetic_le_lem_2282 _ le_top

private theorem matrix_linear_le_of_prime_supp_lem [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : IsDerivEqZeroPred6) (Z : ConvexMeasureBlocksNs2 p dep) (ω : ι → ℝ) (φ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep)
    {s s' : Set (ConvexMeasureNs106 dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      primeSumDef_6 p ω u = primeSumDef_6 p ω t + matrixLinearDef_1512 p ω a → u ∈ s') :
    (Z.G.core_arithmetic_prop_lem_12 s).matrixLinearDef_58 (Z.ϱ φ) ≤ Z.G.core_arithmetic_prop_lem_12 s' := by
  refine matrix_linear_le_of_prime_lem_8 Z.G _ fun u t ht coeff_ne_zero_of_val_lem => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_and, ne_eq, not_not] at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : CoreArithmeticNs2718 p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, core_arithmetic_eq_lem_7230 a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem sum_mem_lem_1860 [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : ConvexMeasureNs106 dep → ℕ) :
    primeSumDef_6 p (wittSubspaceDef_564 T) t = ∑ β ∈ InjSurjStruct dep T, convexMeasureDef_572 p t β := by
  simp only [primeSumDef_6, wittSubspaceDef_564, InjSurjStruct, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem matrix_linear_le_lem_2010 (t : ConvexMeasureNs106 dep → ℕ) (β : ConvexMeasureNs106 dep) : 0 ≤ convexMeasureDef_572 p t β := by
  unfold convexMeasureDef_572
  positivity

private theorem matrix_linear_le_lem_62 [Fintype ι] (t : ConvexMeasureNs106 dep → ℕ) :
    0 ≤ primeSumDef_6 p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact matrix_linear_le_lem_2010 t β
end Cells

theorem log_le_lem_796 : IsCoreArithmeticEqPred1882 := by
  intro scale shift len log_eventually_lem_8 sum_ne_zero_of_abs_lem word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  obtain ⟨hΔ, h_eq_hyp_2552, heN, h_le_hyp_10342, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (ConvexMeasureNs106 dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.abelian_heights_eq_lem_3072
  have hσ1 : 1 ≤ σ := by nlinarith
  have h_le_hyp_3124 : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have h_le_hyp_1950 : 0 < P.N := by linarith
  have h_le_hyp_8256 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) h_le_hyp_1950)
      h_le_hyp_8256 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have h_eq_hyp_3214 := log_eventually_lem_8 p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (convexMeasureDef_214 w ws T (x + x' + e))
    (matrix_linear_prop_lem_2148 _ w ws T _ fun _ => hT)
  have h_eq_hyp_9768 := sum_ne_zero_of_abs_lem p ι dep n a e σ S z T' x' hT'
  set MatrixLinearNs1444 := (convexMeasureDef_214 w ws T (x + x' + e)).eval S.Z.convexMeasureDef_26
  have h_step_hyp_7706 : ∀ v ∈ w :: ws, S.Z.convexMeasureDef_26 (.t v T (x + x' + e)) ≤ MatrixLinearNs1444 :=
    matrix_linear_le_lem_1322 S.Z.convexMeasureDef_26 w ws T _
  have h_step_hyp_62564 : S.Z.L.lift (S.X.CoreArithmeticNs16 P) ≤ MatrixLinearNs1444 := le_sup_right.trans (h_step_hyp_7706 w List.mem_cons_self)
  set sz : Set (ConvexMeasureNs106 dep → ℕ) :=
    {t | ∑ β ∈ InjSurjStruct dep T', (convexMeasureDef_572 p t β - P.Δ + 6) ≤ x' * P.N} with log_height_finrank_log_le_lem_8
  have witt_subspace_eq_zero_lem_174 : (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ 0) ≤ MatrixLinearNs1444 := by
    rw [map_zero, Sub.matrix_linear_le_lem_1668]
    exact bot_le
  have matrix_linear_le_lem_250 : ∀ f g, (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ f) ≤ MatrixLinearNs1444 →
      (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ g) ≤ MatrixLinearNs1444 → (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ (f + g)) ≤ MatrixLinearNs1444 :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le hf hg)
  have hsub : InjSurjStruct dep T ⊆ InjSurjStruct dep T' := fun β hβ => by
    simp only [InjSurjStruct, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((InjSurjStruct dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v ∈ w :: ws, ∀ φ ∈ IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 T) (x * P.N),
      (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ (S.E v * φ)) ≤ MatrixLinearNs1444 := by
    intro v core_arithmetic_eq_lem_15176 φ hφ
    rw [map_mul, Sub.matrix_linear_eq_lem_2128]
    refine (Sub.core_arithmetic_le_lem_2282 _ (matrix_linear_le_of_prime_supp_lem shift S.Z.toConvexMeasureBlocksNs2 (wittSubspaceDef_564 T) φ
      (s' := {t | ∑ β ∈ InjSurjStruct dep T, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (h_step_hyp_7706 v core_arithmetic_eq_lem_15176))
    intro c hc u t ht hut
    have hc' : matrixLinearDef_1512 p (wittSubspaceDef_564 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [sum_mem_lem_1860, sum_mem_lem_1860] at hut
    have hmono :
        ∑ β ∈ InjSurjStruct dep T, convexMeasureDef_572 p t β ≤ ∑ β ∈ InjSurjStruct dep T', convexMeasureDef_572 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => matrix_linear_le_lem_2010 t β
    rw [log_height_finrank_log_le_lem_8] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((InjSurjStruct dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((InjSurjStruct dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have h_step_hyp_34514 : ∀ χ ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 ((1 + e) * P.N),
      (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ χ) ≤ MatrixLinearNs1444 := by
    intro χ hχ
    refine (matrix_linear_le_of_prime_supp_lem shift S.Z.toConvexMeasureBlocksNs2 1 χ ?_).trans
      (h_eq_hyp_3214.2.2.1.trans h_step_hyp_62564)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ matrixLinearDef_1512 p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := matrix_linear_le_lem_62 (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have h_norm_sum_le_hyp_2 : S.Z.convexMeasureDef_26 (.t z T' x') ≤ MatrixLinearNs1444 := by
    refine sup_le ?_ h_step_hyp_62564
    obtain ⟨y, hy, χ, hχ, h_step_hyp_3004⟩ := Submodule.mem_sup.1 hE
    rw [← h_step_hyp_3004]
    refine matrix_linear_le_lem_250 y χ ?_ (h_step_hyp_34514 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ f) ≤ MatrixLinearNs1444) hy
      (fun v f hf => ?_) witt_subspace_eq_zero_lem_174 matrix_linear_le_lem_250
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.core_arithmetic_prop_lem_12 sz).matrixLinearDef_58 (S.Z.ϱ f) ≤ MatrixLinearNs1444) hf
      (fun core_arithmetic_eq_lem_15176 g hg => ?_) witt_subspace_eq_zero_lem_174 matrix_linear_le_lem_250
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact polynomial_rings_le_of_mvpoly_poly_lem_152 v core_arithmetic_eq_lem_15176 φ hφ
  set abelianHeightsDef_72 := coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T' x')
  set J := (convexMeasureDef_214 w ws T (x + x' + e)).eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)
  have h_le_hyp_904 : abelianHeightsDef_72 ≤ S.X.M P := sup_le inf_le_left h_eq_hyp_3214.2.1
  have h_le_hyp_6144 : S.X.CoreArithmeticNs98 P ≤ abelianHeightsDef_72 := h_eq_hyp_3214.1.trans le_sup_right
  have hlen := ((len p (ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toCoreArithmeticNs1034 P S.Z.G
    (convexMeasureDef_572 p) S.Z.L abelianHeightsDef_72 J h_le_hyp_904).1 h_le_hyp_6144 (h_eq_hyp_3214.1.trans hW.1.1) hW.1.2).1
  have hrel : ConvexMeasureNs2062.rel (S.Z.L.lift abelianHeightsDef_72) (S.Z.L.lift J) ≤
      ConvexMeasureNs2062.rel (S.Z.L.lift abelianHeightsDef_72) (S.Z.convexMeasureDef_26 (.t z T' x')) :=
    sub_le_sub_left (ConvexMeasureNs2062.strict.monotone (inf_le_inf_left _ (h_norm_sum_le_hyp_2.trans hW.2.1))) _
  have h_lt_hyp_774 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc ConvexMeasureNs2062.rel abelianHeightsDef_72 J ≤ ConvexMeasureNs2062.rel (S.Z.L.lift abelianHeightsDef_72) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [h_eq_hyp_9768.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) h_lt_hyp_774.le

end Arithmetic2.EffectiveAbcEngine
