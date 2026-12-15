import Proofs.MatrixLinear.MatrixLinearNs1450SubmoduleAbsMem
import Proofs.ArtinGalois.ArtinGaloisNs1886MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExists
import Proofs.ArtinGalois.PolynomialRingsNs632ConvexMeasureEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem abs_exists_lem_402 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {D : PolynomialRingsNs280} (z : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) {t : IsPolynomialRingsEqPred490 D.n ℤ} (l : ∀ i, |t i| ≤ submoduleAbsDef_18) : ∃ B ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, ∀ (v : CoreArithmeticNs1920 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |matrixLinearDef_2 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (matrix_linear_mem_lem_2370 D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have : T ≤ PureShimuraBounds.A 1 submoduleAbsDef_18 := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have : K ≤ PureShimuraBounds.A 6 submoduleAbsDef_18 := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (PureShimuraBounds.MatrixLinearNs1876.abs_le_lem_158 z i)))).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨T ^ 2 * K, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ norm_le_lem_688 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(matrix_linear_mem_lem_2370 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (norm_le_lem_688 w _ a)
  refine (norm_le_lem_688 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem artin_galois_prop_lem_1676 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (m0 : MatrixLinearNs14) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_lt_lem_352 : PolynomialRingsNs736)
    (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticEqPred790 := by
  classical
  intro D ArtinGaloisNs2926 A abs_lt_lem_418 s matrix_linear_exists_lem_470 ⟨t, tb, pt⟩
  have matrix_linear_prop_lem_1706 := MatrixLinearNs160.matrix_linear_eq_lem_14016 abs_lt_lem_418 lv val_fld_3436 complex_analytic_eq_lem_634 matrix_linear_eq_lem_12402 s matrix_linear_exists_lem_470
  obtain ⟨c, PP, ⟨c0, re⟩, _, artin_galois_le_lem_820⟩ := matrix_linear_exists_lem_470
  have matrix_linear_le_lem_2088 := fun P a P' b => MatrixLinearNs160.matrix_linear_prop_lem_468 abs_lt_lem_418 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 prod_mem_of_submodule_lem_12 s (artin_galois_le_lem_820 P a).1 (artin_galois_le_lem_820 P' b).1 ((artin_galois_le_lem_820 P a).2 P' b) ((artin_galois_le_lem_820 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := abs_exists_lem_402 abs_lt_lem_418 s tb
  have : A ≤ A := le_rfl
  have : PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * PureShimuraBounds.A 50 A + PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 99 A := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  generalize PureShimuraBounds.A 50 A = K at *
  intro y₀ k U₀ X hk₀ h_lt_hyp_1476 h_le_hyp_12506 prop_fld_266 h_step_hyp_37660
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have artinGaloisDef_260 := (((lv D 3).1 γ).1 hγ).1
  have hk := (matrix_linear_lt_lem_352 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, convexMeasureDef_126⟩ := complex_analytic_eq_lem_634 D D _ U₀ y₀ ((lv D 3).2 γ artinGaloisDef_260) h_lt_hyp_1476.1
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at cm convexMeasureDef_126
  replace convexMeasureDef_126 := convexMeasureDef_126 h_lt_hyp_1476
  have de := WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 h_step_hyp_37660
  have le : U₀.map (submoduleDef_162 γ).mulVecLin ≤ D.submoduleDef_14 (arithmeticAction γ y₀) := (Submodule.map_mono h_le_hyp_12506).trans cm.ge
  have polynomial_rings_iff_lem_218 : finrank ℚ (D.submoduleDef_14 (arithmeticAction γ y₀)) ≤ finrank ℚ (D.submoduleDef_14 y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (submoduleDef_162 γ).mulVecLin ≠ ⊥ := fun e => prop_fld_266 (le_bot_iff.1 fun a ha => by
    have z : artinGaloisDef_1108 ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.CoreArithmeticNs2664 (arithmeticAction γ y₀) N → D.CoreArithmeticNs2664 y₀ N := fun N h => by
    have := (((matrix_linear_eq_lem_12402 D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this
  generalize U₀.map (submoduleDef_162 γ).mulVecLin = U at convexMeasureDef_126 de le ne
  clear cm
  generalize arithmeticAction γ y₀ = y at hr hk convexMeasureDef_126 le polynomial_rings_iff_lem_218 back
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := (artin_galois_le_lem_820 P hP).1 U y X hr convexMeasureDef_126.1 de
  obtain ⟨y₁, w, core_arithmetic_eq_lem_13896⟩ := t1 D t U y X v pt convexMeasureDef_126.1 ⟨de.1, coreArithmeticDef_584⟩
  choose! Q IsZmodLePred10 hQ using fun P' b => matrix_linear_le_lem_2088 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr convexMeasureDef_126 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast core_arithmetic_eq_lem_15176 p q
  obtain ⟨k₁, i₁, d₁⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := t2 D _ σ y u U _ y₁ mk convexMeasureDef_126 w core_arithmetic_eq_lem_13896
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (polynomial_rings_le_lem_1128 ▸ tr) r'⟩, _,
      ((m0 D (matrixLinearDef_1564 ArtinGaloisNs2926) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    IsZmodLePred10
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((card_le_of_matrix_lem_2 le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((matrix_linear_eq_lem_12402 D).1 U _ y y₁ convexMeasureDef_126 le ne w core_arithmetic_eq_lem_13896)).trans_le polynomial_rings_iff_lem_218, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := matrix_linear_prop_lem_1706 U y y₁ X N₁ convexMeasureDef_126.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem finrank_le_lem_350 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, matrixLinearDef_724, hL⟩ => ⟨Module.finrank_pos.trans_le matrixLinearDef_724, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ matrixLinearDef_724))⟩
theorem artin_galois_eq_lem_3912 (t0 : F.IsAbsIffPred14) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) : PureShimuraBounds.MatrixLinearNs1876.IsAbelianHeightsLePred10 := by
  intro D C c₁ abs_lt_lem_418 nb az norm_le_lem_740 ht lt
  replace matrix_linear_eq_lem_12402 := (matrix_linear_eq_lem_12402 D).2
  have key : ∀ r : ℕ, ∃ b ≤ CoreArithmeticNs1418.absDef_436 (99 * r) c₁, ∀ y k, C.ArtinGaloisNs846 k y → finrank ℚ (D.submoduleDef_14 y) < r →
      ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := MatrixLinearNs2372.MatrixLinearNs1854.matrix_linear_le_of_log_lem_6 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, CoreArithmeticNs1418.core_arithmetic_le_lem_3878 abs_lt_lem_418 (by
        rw [matrix_linear_eq_lem_13958]; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (99 * r) c₁
        repeat' first | exact .coreArithmeticDef_56 (by with_reducible assumption) | exact .core_arithmetic_eq_lem_126 (by decide) | with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
      have e := (matrix_linear_eq_lem_12402 y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, convexMeasureDef_126, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := norm_le_lem_740 y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk convexMeasureDef_126 nm n0 nd
        obtain ⟨N₁, c1, mvpoly_poly_eq_lem_1986⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast mvpoly_poly_eq_lem_1986).trans
          (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (IsPolynomialRingsEqPred490 D.n ℚ) + 1)
  replace β := PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 (β.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_2260 (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 abs_lt_lem_418 (by
    rw [finrank_fin_fun]; exact .mul .abelian_heights_le_lem_14 (.add (.coreArithmeticDef_56 nb) .abelian_heights_le_lem_14)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := finrank_le_lem_350 (κ := Fin (C.r 3)) hζ
  have := PureShimuraBounds.MatrixLinearNs1876.finrank_le_lem_14 az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ PureShimuraBounds.A 9 c₁ := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  intro d y hy hd
  obtain ⟨d0, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, IsHasSumEqPred⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.submoduleDef_14 y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (PureShimuraBounds.ArtinGaloisNs2270.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((matrix_linear_eq_lem_12402 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem artin_galois_eq_lem_6110 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (t0 : PureShimuraBounds.F.IsAbsIffPred22) (artinGaloisDef_132 : PureShimuraBounds.MatrixLinearNs1876.IsAbelianHeightsLePred10) : PureShimuraBounds.IsArtinGaloisEqPred180 := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.matrix_linear_ne_zero_lem_22 n
  have abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear (F R) := s.1.trans (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g.toPolynomialRingsNs712 R)
  have z := fun M l => PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_eq_lem_17296 (nm.nm D M R s l).ζ (g.linear_recurrence_eq_lem_96 R)
  have matrix_linear_mem_lem_616 := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : PureShimuraBounds.A 9 (F R) ≤ PureShimuraBounds.A 9 (F R) := le_rfl
  exact PureShimuraBounds.F.PolynomialRingsNs632.artin_galois_prop_of_finrank_lem_6 f1 t0 _ l.1 l.2.1 (artinGaloisDef_132 D _ _ abs_lt_lem_418 (s.2.1.1.trans (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g.toPolynomialRingsNs712 R)) matrix_linear_mem_lem_616 a b c)
    (Nat.mul_le_mul (PureShimuraBounds.MatrixLinearNs1876.finrank_le_lem_14 (z M l)) (PureShimuraBounds.MatrixLinearNs1876.finrank_le_lem_14 matrix_linear_mem_lem_616)) (PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g.toPolynomialRingsNs712 (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
theorem artin_galois_eq_lem_7652 : PureShimuraBounds.MatrixLinearNs1876.IsMatrixLinearEqPred524 := fun lt F S g re pt D R s => by
  have s' := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_1416 s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_2710 le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_2710 h.2 l⟩⟩
end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
