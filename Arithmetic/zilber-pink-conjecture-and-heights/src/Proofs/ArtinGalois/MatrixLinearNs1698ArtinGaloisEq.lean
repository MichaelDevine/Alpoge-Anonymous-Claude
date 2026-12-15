import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisExists
import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.MatrixLinear.MatrixLinearNs1698SubmoduleExistsPred90
import Proofs.ArtinGalois.MatrixLinearNs1698LogCardLe
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem artin_galois_eq_lem_6672 (E : Ext) (h0 : CardStruct) (wt : CoreArithmeticNs3752) (ackermannBound : MatrixLinearNs1842.IsValNeZeroPred12) (val_fld_146 : IsMatrixLinearIffPred48) {M j R₀ : ℕ} (l : MatrixLinearNs1842.Lw g M) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : MatrixLinearNs1842.IsArtinGaloisExistsPred352 j R₀ g r M fun _ T' O => IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O) :
    MatrixLinearNs1842.IsArtinGaloisExistsPred352 (j + 2) (CoreArithmeticNs1418.E 1 R₀) g r M fun _ T' O => IsValExistsPred86 M T' O := by
  obtain ⟨cc, matrix_linear_eq_lem_3886, rc⟩ := rc
  obtain ⟨_, _, tac_step_4, -⟩ := l.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := E.b.2.2.2.2.1 g r M _ _ tac_step_4
  have M0 := tac_step_4.polynomial_rings_prop_lem_952.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have polynomial_rings_eq_lem_4284 := (((CoreArithmeticNs3538.const 3).mul ((CoreArithmeticNs3538.const q).pow 2)).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2
  have h_step_hyp_54236 := (((CoreArithmeticNs3538.const (Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M))).mul (((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_4284).add CoreArithmeticNs3538.mvpoly_poly_eq_lem).pow (Fintype.card (CombinatoricsGraphNs978 r)))).mul
    (polynomial_rings_eq_lem_4284.mul ((polynomial_rings_eq_lem_4284.mul polynomial_rings_eq_lem_4284).mul (CoreArithmeticNs3538.mvpoly_poly_eq_lem.add ((CoreArithmeticNs3538.const q).mul (CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_4284)))))).add CoreArithmeticNs3538.mvpoly_poly_eq_lem
  obtain ⟨matrixLinearDef_836, h_eq_hyp_5126, h_step_hyp_24788⟩ := h_step_hyp_54236.core_arithmetic_eq_zero_lem_8 (c' := CoreArithmeticNs1418.absDef_436 40 R₀) ((by rw [← eq]; repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34) : CoreArithmeticNs1418.Le 40 (CoreArithmeticNs1418.E 0 R₀) _) hR)
  replace h_step_hyp_54236 : CoreArithmeticNs3538 matrixLinearDef_836 _ := h_step_hyp_24788
  replace h_eq_hyp_5126 : ∀ i, CoreArithmeticNs1418.Le (i + 40) (CoreArithmeticNs1418.E 0 R₀) matrixLinearDef_836 := fun i _ => h_eq_hyp_5126.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.le_add_left _ _) _)
  have matrix_linear_eq_lem_7568 := (((CoreArithmeticNs3538.const 3).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).mul h_step_hyp_54236).pow cc
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((((matrix_linear_eq_lem_7568.add (h_step_hyp_54236.mul matrix_linear_eq_lem_7568)).add (CoreArithmeticNs3538.const M)).add ((CoreArithmeticNs3538.const 3).mul polynomial_rings_eq_lem_4284)).add
    (((CoreArithmeticNs3538.const 3).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).mul h_step_hyp_54236)).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by rw [← eq]; repeat' first | exact h_eq_hyp_5126 _ | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  clear h_eq_hyp_5126 h_step_hyp_24788 eq
  refine ⟨c, complexAnalyticDef_134, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc polynomial_rings_not_lem_24
  have artinGaloisDef_144 : 0 ≤ F := (Nat.cast_nonneg n).trans polynomial_rings_not_lem_24
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℝ, Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) * (2 * F + 1) ^ Fintype.card (CombinatoricsGraphNs978 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [IsConvexMeasureExistsPred82] at hc
  have MatrixLinearSysNs : 1 ≤ Z := IsConvexMeasureExistsPred82 ▸ le_add_of_nonneg_left (by positivity)
  have MatrixLinearNs2338 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, core_arithmetic_le_lem_3520, rc⟩ := rc _ MatrixLinearNs2338
  have CoreArithmeticNs2152 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc CoreArithmeticNs2152
  have combinatoricsGraphDef_76 : 0 ≤ Z * W := by positivity
  have h_lt_hyp_1108 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_3520 (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R₀) complexAnalyticDef_134 (by linarith) (by linarith)
    (by push_cast; linarith) core_arithmetic_le_lem_3520), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have sumDef_200 := log_height_le_lem_88 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧
      (IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : CombinatoricsGraphNs978 r → ℤ) O, (∀ m, |a m| ≤ n) → TensorLiouvilleNs180 M T' k c a O → Q O → subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a}) ≤ tensorLiouvilleDef_70 𝔲 T' →
        ∀ T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T',
        ∀ (K : AlgClosureLoc10) [NumberField K] z z', PolynomialRingsNs1702 M T₁ K z → PolynomialRingsNs1702 M T₁' K z' → ConvexMeasureNs1494 K (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T₁))
          (IsMvpolyPolyCoeffNeZeroPred (co M T₁')) O ∧ IsValExistsPred86 M T₁' O ∧ ¬ WittSubspaceNs24 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ IsValExistsPred86 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q abelianHeightsDef_260 H
    refine abs_eq_lem_1320 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := artin_galois_le_of_card_lem_20 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have complexAnalyticDef_38 := card_prop_of_prime_val_lem (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => combinatorics_graph_le_lem_994 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (log_height_finrank_le_lem_48 h0 k (y' i) ▸ combinatorics_graph_le_lem_2938 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have complexAnalyticDef_128 := card_prop_of_prime_val_lem (Q := fun O => ∃ c, ∃ a : CombinatoricsGraphNs978 r → ℤ, (∀ m, |a m| ≤ n) ∧ IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ TensorLiouvilleNs180 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : CombinatoricsGraphNs978 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ TensorLiouvilleNs180 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => abs_eq_lem_1320 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine combinatorics_graph_le_lem_994 (matrix_linear_prop_of_submodule_card_lem E h0 wt (by linarith) CoreArithmeticNs2152 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, π, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := b
        obtain ⟨_, s, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (OptimalSubvarieties.submoduleDef_14 T').smul_mem (t * 2) (ackermannBound g M l r T' k y' O π p.1 _ p.2 hT' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402
          (((combinatorics_graph_eq_lem_2880 p.2).map _).smul _) polynomial_rings_eq_lem_3516 fun o => ⟨matrix_linear_eq_lem_9246 p.2 o, val_fld_2500 o⟩)
        rw [matrix_linear_eq_lem_9388 _ _ _ _ _ E.artin_galois_le_lem_818.1, smul_smul] at this
        exact le_sup_left (b := subsetEqualIndicator g 𝔲) (by simpa [IsCoreArithmeticLePred110] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine combinatorics_graph_le_lem_994 (log_val_eq_lem wt M0 (artin_galois_prop_of_prime_val_lem_2 wt abelianHeightsDef_260 (artin_galois_prop_of_prime_val_lem_2 wt (combinatorics_graph_le_lem_994 complexAnalyticDef_38 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (log_height_le_lem_88 y') (Nat.cast_nonneg n)))) complexAnalyticDef_128 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (matrix_linear_le_lem_1740 sumDef_200 (by linarith) MatrixLinearSysNs q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, mvpolyPolySuppDef_90, hQ⟩, h_eq_hyp_8952⟩
      refine or_iff_not_imp_left.2 fun mvpoly_poly_eq_lem_1152 => or_iff_not_imp_left.2 fun combinatorics_graph_mem_lem_360 => ?_
      obtain ⟨π, h_step_hyp_35446, h_eq_hyp_8246, IsPolynomialRingsIffPred48⟩ := val_eq_lem_334 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_eq_hyp_8246 (Subtype.ext x)
      have complexAnalyticDef_134 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (coreArithmeticDef_2492.off T' hT'.1).2 o
          have : Nonempty (MatrixLinearNs1568 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using complexAnalyticDef_134
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => IsPolynomialRingsIffPred48 (y' (matrix_linear_eq_of_matrix_lem_1332 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => combinatorics_graph_mem_lem_360 ⟨_, ne none (some m), π, h_step_hyp_35446, ?_⟩,
        le_of_not_gt fun x => combinatorics_graph_mem_lem_360 ⟨_, ne (some m) none, π, h_step_hyp_35446, ?_⟩⟩, mv, ⟨h_eq_hyp_8952, mvpolyPolySuppDef_90, hs, fun z => mvpoly_poly_eq_lem_1152 ⟨mv, ⟨mvpolyPolySuppDef_90,
          matrix_linear_not_of_val_lem hs v0 ha' (zero_mem _) fun m => by simp [injDef_100, z]⟩, hQ⟩, π, h_step_hyp_35446, h_eq_hyp_8246, ha'⟩, hQ⟩
      · rw [hT'.2.2, IsMvpolyPolyCoeffNeZeroPred, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_hyp_35446.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_hyp_35446.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← IsConvexMeasureExistsPred82]
      push_cast
      calc _ ≤ Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) * (2 * F + 1) ^ Fintype.card (CombinatoricsGraphNs978 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => combinatorics_graph_le_lem_994 (key (fun _ => True) (combinatorics_graph_le_lem_994 (r1.resolve_right fun x => nb
      (inj_sum_prod_exists_lem x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun core_arithmetic_eq_lem_18448 => key _ (r2.resolve_right fun x => core_arithmetic_eq_lem_18448
      (artin_galois_eq_lem_10584 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (artin_galois_eq_lem_4930 hu (submodule_eq_lem_238 a)) p p').1.resolve_right fun x => nb (inj_sum_prod_exists_lem
      (combinatorics_graph_prop_lem_1388 E val_fld_146 hu (submodule_eq_lem_238 a) (submodule_eq_of_abs_lem ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : IsCoreArithmeticLePred110 a ∈ 𝔲 := by_contra fun matrix_eq_lem_630 => core_arithmetic_eq_lem_18448 ⟨_, (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submodule_eq_lem_238 a)).2.1,
    fun X x => ⟨x.1, linear_recurrence_iff_lem_90 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := artin_galois_eq_of_prime_lem_122 E hT'.1 (S := coreArithmeticDef_926 ℂ (IsCoreArithmeticLePred110 a)) (((combinatorics_graph_eq_lem_2880 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (matrix_linear_iff_lem_1254 E).1 (sub ⟨x, (matrix_linear_iff_lem_1254 E).2 ⟨_, submodule_matrix_mem_lem_40 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1] at e'
      exact matrix_eq_lem_630 (matrix_linear_mem_of_submodule_matrix_lem_12 (e'.2.2.2 ▸ s)),
    core_arithmetic_le_lem_5684 ((submodule_eq_lem_108 E (submodule_eq_lem_238 a)).2 _ (matrix_linear_eq_of_matrix_lem_1150 (submodule_eq_of_abs_lem ha) (Nat.le_add_right _ _)))⟩
  have sqrtNormIntegralDef := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, -, π, -, core_arithmetic_le_lem_4402, val_fld_2500⟩ := b
  have no := hQ.resolve_right (matrix_linear_not_of_val_lem polynomial_rings_eq_lem_3516 ((map_ne_zero _).2 fun x => core_arithmetic_le_lem_4402 (Subtype.ext x)) val_fld_2500 (𝔲.smul_mem _ hk) (matrix_linear_eq_lem_9246 a))
  exact combinatorics_graph_le_lem_994 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => core_arithmetic_eq_lem_18448 (combinatorics_graph_prop_lem_338 E hu sqrtNormIntegralDef (submodule_eq_of_abs_lem ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (combinatorics_graph_mem_lem_276 E (fun γ h => ((coreArithmeticDef_2492.mem γ).1 h).1) hT'.1
      ⟨w.1, linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E sqrtNormIntegralDef) w.2⟩ ⟨w'.1, linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E sqrtNormIntegralDef) w'.2⟩ o)⟩) le_rfl
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem card_le_lem_894 {j j' b b' M : ℕ} {P} (h : MatrixLinearNs1842.IsArtinGaloisExistsPred352 j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : MatrixLinearNs1842.IsArtinGaloisExistsPred352 j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((CoreArithmeticNs1418.matrix_linear_le_lem_1746 j (Nat.add_le_add_right hb _)).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 hj _)), y.2⟩⟩
theorem artin_galois_prop_of_finrank_card_lem (h0 : CardStruct) (wt : CoreArithmeticNs3752) (gc : IsComplexAnalyticExistsPred40) {M c2 j R₀ : ℕ} (M0 : 0 < M) (h_dvd_hyp_98 : 8 ∣ M) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hM : M ≤ R₀)
    (polynomial_rings_eq_lem_4406 : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, MatrixLinearNs1842.IsArtinGaloisExistsPred352 j R₀ a r M (fun _ _ _ => True) ∧ IsMatrixLinearExistsPred524 a M)
    (d2 : ∀ (X : ℝ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, 2 ≤ X →
      PolynomialRingsNs1702 M T k y → CoreArithmeticStruct472 X T → ∃ g₀ < g, ∃ (T₀ : ArtinGaloisNs1088 (g₀ + r)) (val_fld_1400 : Sub r) (k₀ : AlgClosureLoc10) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ PolynomialRingsNs1702 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      PolynomialRingsNs2078 val_fld_1400 ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_step_hyp_18052 𝔲 (Y : ℝ), PolynomialRingsNs2078 𝔲 → σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' →
      F.ArtinGaloisNs4 (absDef_574 g₀ r) (OptimalSubvarieties.co M) σ T₀ h_step_hyp_18052 → IsCoreArithmeticExistsPred424 (𝔲 ⊔ val_fld_1400) Y h_step_hyp_18052 T₀ → IsCoreArithmeticExistsPred424 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ CoreArithmeticNs1418.absDef_436 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs2078 𝔲 → PolynomialRingsNs1702 M T k y →
      PolynomialRingsNs1702 M T' k y' → CoreArithmeticStruct472 A T' →
      ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, mvpoly_poly_eq_lem_1986, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, sumProdDef_16, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow c2
  have matrix_linear_eq_lem_7568 := (((((CoreArithmeticNs3538.const q).add CoreArithmeticNs3538.mvpoly_poly_eq_lem).pow 2).mul (pE.pow 4)).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow c1
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := (((CoreArithmeticNs3538.mvpoly_poly_eq_lem.add ((pE.pow 3).mul matrix_linear_eq_lem_7568)).add (CoreArithmeticNs3538.const M)).add ((CoreArithmeticNs3538.polynomial_rings_eq_lem_6.add matrix_linear_eq_lem_7568).pow c2)).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.core_arithmetic_le_lem_1936 hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨c, complexAnalyticDef_134, fun A A2 𝔲 T T' k _ y y' hu hT hT' IsConvexMeasureLePred102 => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear complexAnalyticDef_134 hR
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
    obtain ⟨B, -, hB⟩ := hc0 a complex_analytic_eq_lem_432 A' MatrixLinearNs2338
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a complex_analytic_eq_lem_432)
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
theorem artin_galois_le_lem_2716 (E : Ext) (h0 : CardStruct) (wt : CoreArithmeticNs3752) (ackermannBound : MatrixLinearNs1842.IsValNeZeroPred12) (val_fld_146 : IsMatrixLinearIffPred48) (rc : MatrixLinearNs1842.IsArtinGaloisLePred60) (matrix_linear_exists_lem_470 : MatrixLinearNs1842.IsArtinGaloisExistsPred204) (d1 : MatrixLinearNs1842.IsArtinGaloisExistsPred54)
    (d2 : MatrixLinearNs1842.IsFinrankExistsPred56) {M R : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, MatrixLinearNs1842.Lw a M ∧ MatrixLinearNs1842.MatrixLinearNs952 a r M R) → MatrixLinearNs1842.IsArtinGaloisExistsPred352 31 (CoreArithmeticNs1418.absDef_436 (198 * (g + 1)) (CoreArithmeticNs1418.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have tac_step_4 : ∀ a ≤ g, ArtinGaloisNs636 a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (tac_step_4 g le_rfl).elim fun _ x => x.elim fun _ y => y.polynomial_rings_prop_lem_952.1
  have coreArithmeticDef_926 : ∀ a ≤ g, Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2 ≤ CoreArithmeticNs1418.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 70) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  have u0 := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (198 * g) (CoreArithmeticNs1418.E 71 R)
  have u1 := u0.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 99 _)
  have IsCoreArithmeticEqPred2272 := artin_galois_eq_lem_6672 E h0 wt ackermannBound val_fld_146 l (hR.E 70) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hg) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hr) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at IsCoreArithmeticEqPred2272
  obtain ⟨c2, polynomial_rings_eq_lem_4406, d2⟩ := d2 g M tac_step_4 r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := artin_galois_prop_of_finrank_card_lem h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).absDef_436 _)
    ((CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ hM).trans u0) ((CoreArithmeticNs1418.up polynomial_rings_eq_lem_4406).trans u0) (fun a ha => (coreArithmeticDef_926 a ha).trans u0)
    (fun a ha => ⟨card_le_lem_894 (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) _), (tac_step_4 a ha.le).elim fun _ x => x.elim fun _ y => y.galois_mem_lem_4⟩) d2
  obtain ⟨IsCoreArithmeticLtPred24, matrix_det_ne_zero_of_lin_indep_lem_4, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272
  obtain ⟨cd, IsMvpolyPolyCardExistsPred10, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, mvpoly_poly_eq_lem_1986, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, sumProdDef_16, hq⟩ : ∃ q ≤ CoreArithmeticNs1418.E 71 R, Fintype.card (tensorLiouvilleDef_74 g r M) ^ 2 ≤ q := ⟨_, le_rfl, coreArithmeticDef_926 g le_rfl⟩
  replace matrix_det_ne_zero_of_lin_indep_lem_4 := matrix_det_ne_zero_of_lin_indep_lem_4.trans u1
  replace IsMvpolyPolyCardExistsPred10 := (CoreArithmeticNs1418.up IsMvpolyPolyCardExistsPred10).trans u1
  replace mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs1418.up mvpoly_poly_eq_lem_1986).trans u1
  replace sumProdDef_16 := sumProdDef_16.trans u1
  have p1 := ((CoreArithmeticNs3538.const q).add CoreArithmeticNs3538.mvpoly_poly_eq_lem).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((((p1.pow IsCoreArithmeticLtPred24).add (p1.pow cd)).add (((p1.pow cd).add CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow cp)).add
    (p1.add (((p1.pow cd).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c1))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.core_arithmetic_le_lem_1936 (((hR.E 71).absDef_436 (198 * g)).absDef_436 99) (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  rw [CoreArithmeticNs1418.abs_le_lem_1250, CoreArithmeticNs1418.abs_le_lem_1250, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at complexAnalyticDef_134
  clear matrix_det_ne_zero_of_lin_indep_lem_4 IsMvpolyPolyCardExistsPred10 mvpoly_poly_eq_lem_1986 sumProdDef_16 bp polynomial_rings_eq_lem_4406 u1 u0 coreArithmeticDef_926
  refine ⟨c, complexAnalyticDef_134, fun A A2 => ?_⟩
  replace complexAnalyticDef_134 := fun x y B => CoreArithmeticNs1418.core_arithmetic_le_lem_3520 (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).absDef_436 _) (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ _) complexAnalyticDef_134
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have MatrixLinearNs2338 : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have CoreArithmeticNs1616 : 0 ≤ (((q : ℝ) + 1) * A) ^ IsCoreArithmeticLtPred24 := by positivity
  have CoreArithmeticNs3740 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have MatrixLinearNs1676 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have PolynomialRingsNs1568 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace complexAnalyticDef_134 := fun B => complexAnalyticDef_134 (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le PolynomialRingsNs1568).trans (by linarith))
  obtain ⟨B, core_arithmetic_le_lem_3520, IsCoreArithmeticEqPred2272⟩ := IsCoreArithmeticEqPred2272 _ MatrixLinearNs2338
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, complexAnalyticDef_134 B core_arithmetic_le_lem_3520, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear complexAnalyticDef_134 core_arithmetic_le_lem_3520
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
end
