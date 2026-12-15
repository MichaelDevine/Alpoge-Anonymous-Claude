import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.WittSubspace.WittSubspaceLawsNs2PrimeSpectrumIdeal
import Proofs.SchemesCurves.WittSubspaceLawsNs2MapSmul
import Proofs.ArtinGalois.WittSubspaceLawsNs2MvpolyPolyLe
import Proofs.ArtinGalois.WittSubspaceLawsNs2ArtinGaloisEqPart3
import Proofs.ArtinGalois.WittSubspaceLawsNs2ArtinGaloisEq
import Proofs.SchemesCurves.WittSubspaceLawsNs2SchemesCurvesMem

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.AbelianHeightsNs358
open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 IsDedekindDomain EffectiveForm
open scoped Classical

theorem convex_measure_prop_lem {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (matrix_eq_zero_lem_168 : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : WittSubspaceNs18 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.combinatorics_graph_le_lem_538 ≤ combinatorics_graph_le_lem_538 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := witt_subspace_exists_lem_100 hg s
  have ConvexMeasureNs1902 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 ConvexMeasureNs1902.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ κ : WittSubspaceNs18 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ ConvexMeasureNs1902.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [WittSubspaceNs18.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, linear_recurrence_eq_lem_486, fun j hj => linear_recurrence_eq_lem_500 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 ConvexMeasureNs1902
  have mvpoly_poly_eq_lem_1986 : κ.α ≤ α := le_of_mul_le_mul_right (linear_recurrence_eq_lem_320 ▸ f1) ConvexMeasureNs1902
  have polynomial_rings_eq_lem_4406 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ ConvexMeasureNs1902]; linarith
  have polynomial_rings_eq_lem_3516 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [linear_recurrence_eq_lem_500 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have polynomial_rings_exists_lem_690 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.witt_subspace_le_lem_100 mvpoly_poly_eq_lem_1986 2) (linear_recurrence_eq_lem_486 ▸ polynomial_rings_eq_lem_3516) (by positivity) (by positivity)
  have core_arithmetic_le_lem_4402 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have val_fld_2500 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' ConvexMeasureNs1902]
    rw [div_le_iff₀ hε] at matrix_eq_zero_lem_168
    linarith
  have val_fld_2352 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, WittSubspaceNs18.combinatorics_graph_le_lem_538]
  linarith

def IsPrimeSpectrumFinrankValExistsPred : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, expDef_4 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, IsSumSchemeExistsPred C (l.valuation F).valuationSubring s ∧ combinatorics_graph_le_lem_538 g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ polynomial_rings_prop_of_finrank_lem C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ polynomial_rings_prop_of_finrank_lem C m

theorem exp_le_lem_2 (h_log_le_hyp_542 : Scheme.SchemesCurvesStruct48) (h_eq_hyp_7876 : IsWittSubspaceLePred186) (h_le_hyp_5486 : IsArtinGaloisExistsPred8) (h_exists_hyp_322 : Base)
    (h_ne_zero_hyp_538 : IsFinPlaceIdealValIffPred2) (h_step_hyp_15928 : ArtinGaloisDefsNs) (h_step_hyp_45124 : IsFinrankIffPred6) (hSP : IsMvpolyPolyFinrankExistsPred86) (h_step_hyp_48964 : IsFinrankExistsPred104) : IsPrimeSpectrumFinrankValExistsPred := by
  obtain ⟨cn, matrix_deriv_coeff_eq_lem, mkPlacedTensor, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, core_arithmetic_eq_lem_25240, t₀, matrix_linear_eq_zero_of_norm_lem_2, h_step_hyp_48964⟩ := h_step_hyp_48964
  obtain ⟨cc, prod_eq_of_matrix_sum_lem, h_step_hyp_45124⟩ := h_step_hyp_45124
  obtain ⟨linearRecurrenceDef_38, matrix_linear_eq_of_matrix_lem_1076, h_step_hyp_43616⟩ : ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℕ, ArtinGaloisNs2378 c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (ArtinGaloisNs2378.core_arithmetic_le_lem_2132 (by fun_prop) (by fun_prop)).primePrimeDef_2, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ArtinGaloisNs2132, ArtinGaloisNs2378 c ∧ ∀ p,
      c p = expDef_4 (p.2.2.2.val / (4 * (|matrix_deriv_coeff_eq_lem (p.1, p.2.1)| + 1))) :=
    ⟨_, ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (matrix_deriv_coeff_eq_lem (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ArtinGaloisNs2132, ArtinGaloisNs2378 c ∧ ∀ p,
      c p = expDef_4 (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|matrix_deriv_coeff_eq_lem (p.1, p.2.1)| + 1)))) :=
    ⟨_, ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (matrix_deriv_coeff_eq_lem (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), linearRecurrenceDef_38 p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, h_step_hyp_8084, en, matrix_linear_eq_lem_13958, mvpoly_poly_submodule_exists_lem_6⟩ := hSP g d hg
  obtain ⟨N₀, A₀, coreArithmeticDef_782, e₀, hfb⟩ := h_step_hyp_48964 g n hg
  obtain ⟨J, h_step_hyp_21608⟩ : ∃ J, J = linearRecurrenceDef_38 (g, d, m, expDef_4 ε) := ⟨_, rfl⟩
  have matrix_eq_zero_lem_168 := convex_measure_prop_lem hg hε (J := J) (by rw [h_step_hyp_21608, h_step_hyp_43616]; exact Nat.le_ceil _)
  have hpa : |h_step_hyp_8084| + 1 ≠ 0 := by positivity
  have h_abs_ne_zero_hyp_6 : (|A₀| + 1) * (|h_step_hyp_8084| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_hyp_8084| + 1)) * (|h_step_hyp_8084| + 1) = ε / 4 := by field_simp
  have matrix_linear_eq_lem_6442 : ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) * ((|A₀| + 1) * (|h_step_hyp_8084| + 1)) = ε / 4 := by
    field_simp
  have h_lt_hyp_118 : 0 < ε / (4 * (|h_step_hyp_8084| + 1)) := by positivity
  have h_lt_hyp_134 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) := by positivity
  obtain ⟨h_step_hyp_28240, coreArithmeticDef_570, h_ne_zero_hyp_184⟩ := hfb J d m _ hm h_lt_hyp_118
  obtain ⟨MatrixLinearNs2194, mvpoly_poly_eq_lem_1066, hc⟩ := h_step_hyp_45124 N₀ g _ h_lt_hyp_134
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MatrixLinearNs2194| + d * |h_step_hyp_28240|, by
    simp only [e1, e2, coreArithmeticDef_570, mvpoly_poly_eq_lem_1066, h_step_hyp_21608, coreArithmeticDef_782, e₀, en, matrix_linear_eq_lem_13958], ?_⟩
  clear coreArithmeticDef_570 mvpoly_poly_eq_lem_1066 h_step_hyp_21608 coreArithmeticDef_782 e₀ en matrix_linear_eq_lem_13958 e1 e2 h_step_hyp_43616
  intro F _ _ C S r hd hgen h_step_hyp_58940 hS
  obtain ⟨z, G, matrix_linear_eq_lem_8968, h_eq_hyp_7622⟩ := mvpoly_poly_submodule_exists_lem_6 F C S hd hgen h_step_hyp_58940
  obtain ⟨K, _, _, _, _, j, P, h_step_hyp_61474, h_step_hyp_43076, hH, h_ne_zero_hyp_280, log_height_finrank_le_lem_62⟩ := h_exists_hyp_322 F C n z G matrix_linear_eq_lem_8968
  have hg' : genus ArtinGaloisStruct462 K = g := h_step_hyp_43076.trans hgen
  obtain ⟨Y, s, b, V, h_step_hyp_59480, h_step_hyp_32652, h_step_hyp_5004, hvol⟩ := h_ne_zero_hyp_184 F K P hd hg'
  have h_step_hyp_59144 : P.WittSubspaceNs42 F Y.x := h_step_hyp_59480.rat
  have hcmp := hc F K C j h_step_hyp_61474 n P Y s b V log_height_finrank_le_lem_62 h_step_hyp_59480 h_step_hyp_5004
  have hg2 : 2 ≤ genus ArtinGaloisStruct462 K := hg' ▸ hg
  have h_eq_hyp_4166 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_144 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_step_hyp_27298, h_supp_coeff_le_hyp⟩ := card_le_lem_860 S fun l => r l + ε
  have h_le_hyp_12520 : ∀ l, CoreArithmeticNs928 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_ne_zero_hyp_538 F K C j h_step_hyp_61474 n P Y l s hg2 log_height_finrank_le_lem_62 h_step_hyp_59144 h
    rw [h_step_hyp_27298]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_eq_zero_lem_168 ν m s h1 h2 h3
        exact .inr ⟨κ, witt_subspace_lt_lem_40 h4 linear_recurrence_eq_lem_500, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (abelian_heights_prop_lem_478 (h_log_le_hyp_542 F C _ (ArtinGaloisNs2644.core_arithmetic_exists_lem_6 _) (h_step_hyp_58940 _ hl)))
      exact witt_subspace_prop_of_sum_lem_18 J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_step_hyp_8084| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurve.bound at h_eq_hyp_7622
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) hD
    have h3 := le_abs_self h_step_hyp_8084
    linarith
  have hb := h_step_hyp_32652.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] ArtinGaloisStruct462 := IsAlgClosed.lift
  let _ : Algebra E ArtinGaloisStruct462 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_hyp_41572, h_step_hyp_37330⟩ := h_step_hyp_15928 F K C j h_step_hyp_61474 n P log_height_finrank_le_lem_62 E C' p hcomp hp
  have h_step_hyp_36972 : ∀ y, P.WittSubspaceNs42 F y → P.WittSubspaceNs42 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_le_hyp_7938 : ∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j' := fun y hy => (h_step_hyp_37330 y).1 (h_step_hyp_36972 y hy)
  refine (h_le_hyp_5486 E K C' j' h_step_hyp_41572 Y m _ (h_le_hyp_7938 _ h_step_hyp_59144) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : WittSubspaceNs2.FinPlaceDetStruct P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_eq_hyp_7876 E K C' j' h_step_hyp_41572 F n P Y σ m h_le_hyp_7938 h_step_hyp_59144 _
        (ArtinGaloisNs2644.submodule_matrix_sum_mem_lem C' j' h_step_hyp_41572 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have core_arithmetic_eq_lem_15176 := hvol E R N f γ γ' hIn h_le_hyp_12520 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_le_hyp_4158 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine ArtinGaloisNs2644.tensorLiouvilleDef_6 core_arithmetic_eq_lem_15176 hEF (Nat.cast_nonneg _) ?_
  refine ArtinGaloisNs2644.abelian_heights_le_of_abs_lem hc1 hε hL hD h_eq_hyp_4166 h_finrank_le_hyp_144 (abs_nonneg _) (abs_nonneg _) he1 matrix_linear_eq_lem_6442
    h_lt_hyp_118.le h_lt_hyp_134.le hQ hb (sub_add_cancel _ _).ge h_supp_coeff_le_hyp.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem abelian_heights_eq_lem_572 (h : IsPrimeSpectrumFinrankValExistsPred) (hF : AbelianHeightsStruct180) : IsPrimeSpectrumFinrankValExistsPred4 := by
  obtain ⟨c, prod_eq_of_matrix_sum_lem, h⟩ := h
  have t : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => expDef_4 (p.2.2.2.val / 2) :=
    ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, expDef_4 (p.2.2.2.val / 2)),
    prod_eq_of_matrix_sum_lem.comp (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen h_step_hyp_58940 hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen h_step_hyp_58940 hS
  have e1 : V ≤ degree_2 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : degree_2 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_le_hyp_4158 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have matrix_linear_eq_lem_9940 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (discr_log_abs_le_lem_22 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end Arithmetic2.Parshin.WittSubspaceLawsNs2.AbelianHeightsNs358

namespace Arithmetic2.EffectiveForm
open Parshin WittSubspaceLawsNs2

theorem abelian_heights_eq_lem_524 : IsWittSubspaceEqPred1504 := fun g l f c p b =>
  have polynomial_rings_mem_lem_312 := ArtinGaloisNs886 g.scheme_eq_lem_210
  AbelianHeightsNs358.abelian_heights_eq_lem_572 (AbelianHeightsNs358.exp_le_lem_2 g.scheme_eq_lem_232 (artin_galois_eq_lem_872 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.val_fld_3984 polynomial_rings_mem_lem_312)
    (SchemesCurvesNs336 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.place g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_5086 g.val_fld_4454 g.val_fld_5466 g.val_fld_6662 polynomial_rings_mem_lem_312)
    (SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower) l (ArtinGaloisNs2360 g.scheme_eq_lem_210 g.place) c p b) f

end Arithmetic2.EffectiveForm
