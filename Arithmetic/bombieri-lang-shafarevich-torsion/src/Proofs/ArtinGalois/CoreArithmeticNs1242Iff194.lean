import Proofs.ArtinGalois.UniformBoundsArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3646MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs1242CoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CoreArithmeticNs1242
open IntermediateField GT ArtinGaloisNs3042 Submodule Set Filter
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (matrix_linear_eventually_of_submodule_lem_2 submodule_prod_eventually_lem val_iff_lem_400 matrix_linear_mem_lem_1402 prime_eventually_lem_2)
open DynamicalSetting (ArtinGaloisStruct462)
open UniformBounds.CoreArithmeticNs3646 (matrix_linear_eq_lem_10214 matrix_linear_mem_of_submodule_card_lem coeff_tot_deg_le_of_abs_lem)
theorem val_iff_lem_194 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    ArtinGaloisNs1958 D O m (g * π ^ q) 1 ↔ ArtinGaloisNs1958 D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => core_arithmetic_iff_lem_514 _ n g q _
theorem artin_galois_eq_lem_2332 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108) (lim : UniformBounds.CombinatoricsGraphNs804) : UniformBounds.IsSubmoduleIffPred8 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 _ _ W hW m m1 N ρ V K polynomial_rings_eq_lem_1896 hV hK
  have matrix_linear_eq_lem_7804 : MatrixLinearNs2160.MatrixLinearNs2412.IsSubmoduleIffPred48 ArtinGaloisStruct462 := MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804
  have artinGaloisDef_1580 : ArtinGaloisNs ArtinGaloisStruct462 R := h_step_hyp_28236.trans polynomial_rings_eq_lem_7266.fg
  have _b := matrix_linear_eq_lem_10214 h_step_hyp_28236
  have _c := matrix_linear_eq_lem_10214 artinGaloisDef_1580
  obtain ⟨D', abelianHeightsDef_16, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 (τ ⊕ κ) _ (artin_galois_prop_lem_1352 tb polynomial_rings_eq_lem_7266.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_28236 τ t tb).1
  have rel := (matrix_linear_iff_lem_120 ArtinGaloisStruct462 Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr abelianHeightsDef_16 polynomial_rings_eq_lem_7266 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, integralDef_28, rfl⟩ := Submodule.fg_def.1 polynomial_rings_eq_lem_1896
  have artinGaloisDef_540 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] C j J, MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (span Ω v) ^ (J - i) * IsPolynomialRingsExistsPred102 _ _ (K i), C g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, IsProdLePred14, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := ArtinGaloisStruct462) artinGaloisDef_540).pow n
    have f2 := fun n => (fg_span (R := ArtinGaloisStruct462) integralDef_28).pow n
    have linear_recurrence_eq_lem_228 := (f2 e).mul (fg_span IsProdLePred14)
    obtain ⟨M, -, tac_step_4, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul linear_recurrence_eq_lem_228) D' abelianHeightsDef_16
    have MatrixLinearNs2048 : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (val_iff_lem_194 u.1).2 ((rel O o _ _ _).1 (by
      have o' : MatrixLinearRingNs4 ArtinGaloisStruct462 O := o.ideal_prime_eq_zero_lem
      have t0 : span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω R ∘ t))) ≤ submoduleDef_152 D' 0 1 ArtinGaloisStruct462 o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [core_arithmetic_eq_zero_lem_680.2 (map_one _).le, core_arithmetic_eq_zero_lem_680.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span ArtinGaloisStruct462 v ≤ submoduleDef_152 D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.mvpoly_poly_eq_lem O))) ArtinGaloisStruct462 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((val_iff_lem_194 u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have polynomial_rings_lt_lem_158 : span ArtinGaloisStruct462 w ≤ submoduleDef_152 D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.mvpoly_poly_eq_lem O))) ArtinGaloisStruct462 o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((val_iff_lem_194 u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := artin_galois_le_lem_2366 (submodule_abs_le_lem_44 t0 (Fintype.card τ * (a + 1))) (submodule_abs_le_lem_44 v0 a)
      have g2 := artin_galois_le_lem_2366 (submodule_abs_le_lem_44 t0 (Fintype.card τ * r)) (artin_galois_le_lem_2366 (submodule_abs_le_lem_44 v0 e) polynomial_rings_lt_lem_158)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.mvpoly_poly_eq_lem O = 0
      · simp only [abs_eq_zero_lem_190 (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, core_arithmetic_eq_zero_lem_1046 _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [tac_step_4, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.sum_exists_lem_6⟩, prime_eventually_lem_2,
      (eventually_ge_atTop r).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop), ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (Fintype.card τ * r)) linear_recurrence_eq_lem_228).1, ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f2 e) (fg_span IsProdLePred14)).1, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (Fintype.card τ * (a + 1)),
      matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (Fintype.card τ * r), matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 integralDef_28 a, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 integralDef_28 e, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.1 w IsProdLePred14, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 v integralDef_28,
      (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 w IsProdLePred14] with p tac_step_4 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 fr hp pr mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 h_eq_hyp_6982 c1 c2 _ C j J hC hj matrix_eq_zero_lem_168 g hg
    obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
    obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have ConvexMeasureNs1344 : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at matrix_eq_zero_lem_168
      omega
    have e1 : matrixLinearDef_666 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 _ ∘ t)) := by
      rw [image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (submodule_prod_eventually_lem _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine matrix_linear_mem_of_submodule_card_lem (k := PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) p C hC.lin (matrixLinearDef_666 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := tac_step_4 C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [mvpoly_poly_eq_lem_1986.1, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_3516.1, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982.1, coeff_tot_deg_le_of_abs_lem, e1, ← p1, ← ConvexMeasureNs1344]
      exact hx)
    exact subset_span ⟨x', MatrixLinearNs2048 x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end UniformBounds.CoreArithmeticNs1242
