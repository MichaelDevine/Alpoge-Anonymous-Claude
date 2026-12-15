import Proofs.WittSubspace.WittSubspaceLawsNs2FinPlaceIdeal
import Proofs.ArtinGalois.WittSubspaceLawsNs2AbelianHeightsLe
import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 IsDedekindDomain
open scoped Classical

def IsPrimeSpectrumIdealNormIdealExistsPred32 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, IsSumSchemeExistsPred C (l.valuation F).valuationSubring s ∧ combinatorics_graph_le_lem_538 g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ polynomial_rings_prop_of_finrank_lem C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ polynomial_rings_prop_of_finrank_lem C m

theorem card_le_lem_860 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * val_iff_lem_8 l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [val_iff_lem_8, FinitePlace.maximalIdeal_mk, hl]

theorem exp_le_lem_2 (pl : WittSubspaceNs188) (h_log_le_hyp_542 : Scheme.SchemesCurvesStruct48) (h_eq_hyp_7876 : IsWittSubspaceLePred186) (h_le_hyp_5486 : IsArtinGaloisExistsPred8) (h_exists_hyp_322 : Base)
    (h_ne_zero_hyp_538 : IsFinPlaceIdealValIffPred2) (h_step_hyp_15928 : ArtinGaloisDefsNs) (h_step_hyp_45124 : CoreArithmeticNs152) (h_mem_hyp_258 : Data2.IsArtinGaloisExistsPred464)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) (h_step_hyp_48964 : IsFinPlaceFinrankExistsPred10) : IsPrimeSpectrumIdealNormIdealExistsPred32 := by
  intro g d hg
  obtain ⟨n, h_step_hyp_8084, mvpoly_poly_submodule_exists_lem_6⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_step_hyp_48964 g n hg
  obtain ⟨h_step_hyp_40598, h_step_hyp_37552, h_step_hyp_41694⟩ := h_mem_hyp_258 g ((N₀ + 1) ^ 2)
  refine ⟨h_step_hyp_40598 * (|A₀| * |h_step_hyp_8084|), fun m ε hm hε => ?_⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := convex_measure_prop_lem hg hε
  have hpa : |h_step_hyp_8084| + 1 ≠ 0 := by positivity
  have h_abs_ne_zero_hyp_6 : (|A₀| + 1) * (|h_step_hyp_8084| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_hyp_8084| + 1)) * (|h_step_hyp_8084| + 1) = ε / 4 := by field_simp
  have matrix_linear_eq_lem_6442 : ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) * ((|A₀| + 1) * (|h_step_hyp_8084| + 1)) = ε / 4 := by
    field_simp
  have h_lt_hyp_118 : 0 < ε / (4 * (|h_step_hyp_8084| + 1)) := by positivity
  have h_lt_hyp_134 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) := by positivity
  obtain ⟨h_step_hyp_28240, h_ne_zero_hyp_184⟩ := hfb J d m _ hm h_lt_hyp_118
  obtain ⟨MatrixLinearNs2194, hc⟩ := h_step_hyp_45124 N₀ g _ h_lt_hyp_134
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MatrixLinearNs2194| + d * |h_step_hyp_28240|,
    h_step_hyp_40598 * (|A₀| * |h_step_hyp_8084| + |A₀| * d + d) + d * |MatrixLinearNs2194|, ?_⟩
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
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (h_step_hyp_41694 K Y s b V h_step_hyp_59480.branch (by
      have := h_step_hyp_59480.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show deg_ne_lem Y ≤ N₀ by omega)
      rw [Data2.ConvexMeasureNs1206]
      nlinarith) h_step_hyp_5004) h_eq_hyp_4166.le
    have c2 := mul_le_mul_of_nonneg_left hb h_eq_hyp_4166.le
    have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have combinatoricsGraphDef_634 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_144 (abs_nonneg A₀)
    have combinatoricsGraphDef_290 : h_step_hyp_40598 * (finrank ℚ F * (ht b + 1)) ≤ h_step_hyp_40598 * (|A₀| * (|h_step_hyp_8084| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_37552
    have polynomial_rings_prop_lem_1164 := mul_le_mul h_finrank_le_hyp_144 (neg_le_abs MatrixLinearNs2194)
    have matrix_linear_prop_lem_1382 := (mul_le_mul_of_nonneg_left (neg_le_abs MatrixLinearNs2194) h_eq_hyp_4166.le).trans (mul_le_mul_of_nonneg_right h_finrank_le_hyp_144 (abs_nonneg _))
    have matrix_linear_prop_lem_1058 := mul_nonneg h_eq_hyp_4166.le (mul_nonneg h_lt_hyp_134.le polynomial_rings_eq_lem_496)
    linarith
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

theorem discr_log_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem abelian_heights_eq_lem_572 (h : IsPrimeSpectrumIdealNormIdealExistsPred32) (hF : AbelianHeightsStruct180) : IsPrimeSpectrumIdealNormIdealExistsPred8 := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen h_step_hyp_58940 hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen h_step_hyp_58940 hS
  have e1 : V ≤ degree_2 C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : degree_2 C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_le_hyp_4158 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have matrix_linear_eq_lem_9940 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (discr_log_abs_le_lem_22 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem core_arithmetic_eq_lem_374 (h : IsPrimeSpectrumIdealNormIdealExistsPred32) : IsPrimeSpectrumFinrankValExistsPred2 := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp h_step_hyp_58940 hS n t s γ γ' a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen h_step_hyp_58940 hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have log_sum_prod_exists_lem : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := discr_log_abs_le_lem_22 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (witt_subspace_le_lem_866 hg (abelian_heights_le_lem_430 h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have mvpoly_poly_eq_lem_1986 : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (add_nonneg hL hD)
  have polynomial_rings_eq_lem_3516 := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have polynomial_rings_exists_lem_690 := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem witt_subspace_le_lem_406 (h : IsPrimeSpectrumFinrankValExistsPred2) : IsPrimeSpectrumFinrankLogExistsPred := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp h_step_hyp_58940 hS => h F E C C' p S (fun l => r l) hd hgen hp h_step_hyp_58940
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, abelian_heights_prop_lem_478 h, (witt_subspace_le_lem_648 hg _).trans (by exact_mod_cast h')⟩

end Arithmetic2.Parshin.WittSubspaceLawsNs2
