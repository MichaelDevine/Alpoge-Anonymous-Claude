import Proofs.CoreArithmetic.AbelianSettingAbelianHeightsNs206
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic2.V.EffectiveForm

namespace AbelianHeightsNs206

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g r d : ℕ} (hr : r ≤ g) {h h_step_hyp_10276 PolynomialRingsNs1906 Sc L : ℝ}
    (h_sum_hyp_242 : 0 ≤ h_step_hyp_10276) (h_step_hyp_18126 : 0 ≤ PolynomialRingsNs1906) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (h_step_hyp_10276 + PolynomialRingsNs1906 + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + h_step_hyp_10276 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (h_step_hyp_10276 + PolynomialRingsNs1906) + (G' (g + d) : ℝ) * L := by
  have hG := matrix_eq_zero_lem_168.1
  have hlift := matrix_eq_zero_lem_168.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.core_arithmetic_le_lem_2330 (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.witt_subspace_le_lem_236 g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.tensor_liouville_le_lem_8 h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.log_le_lem_14 (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.abelian_heights_le_lem_2 hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have norm_le_lem_480 : (r + 1) * (r + 1) ≤ G^[2] b := hG.tensor_liouville_le_lem_8 hr1 hr1
    have h_le_hyp_5428 : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.tensor_liouville_le_lem_8 (hG.up hr1 (by norm_num)) norm_le_lem_480
    have hM' : M ≤ G^[4] b := by
      have := hG.tensor_liouville_le_lem_8 h_le_hyp_5428 (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.tensor_liouville_le_lem_8 hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have val_fld_918 : A ≤ G^[5] g := hG.up (hG.abelian_heights_le_lem_2 (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.log_le_lem_14 val_fld_918 h5) (by norm_num)
  have norm_le_lem_26 : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨h_step_hyp_6076, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.core_arithmetic_le_lem_262 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have h_poly_hyp_102 : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.core_arithmetic_le_lem_262 3 _)
      exact hG.up (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 hg3 h_poly_hyp_102)) (by norm_num)
    exact hlift.le (hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h_step_hyp_6076 hd) hB) (by norm_num)
  have h_ne_zero_hyp_1604 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have h_le_hyp_11460 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast norm_le_lem_26
  have h_step_hyp_24486 : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have h_le_hyp_10606 : Sc ≤ (M : ℝ) * (h_step_hyp_10276 + PolynomialRingsNs1906 + d) := by
    rw [h_step_hyp_24486]; nlinarith [hSc]
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + h_step_hyp_10276 + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (h_step_hyp_10276 + M * (h_step_hyp_10276 + PolynomialRingsNs1906 + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (h_step_hyp_10276 + PolynomialRingsNs1906) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg h_ne_zero_hyp_1368 h_step_hyp_18126, mul_nonneg (mul_nonneg h_ne_zero_hyp_1368 prop_fld_1538) h_step_hyp_18126]
    _ ≤ (G' g : ℝ) * (h_step_hyp_10276 + PolynomialRingsNs1906) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem log_height_le_of_mvpoly_poly_lem {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem discr_log_abs_le_lem_24 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end AbelianHeightsNs206

open SchemesCurvesNs818 AbelianHeightsNs206 in
theorem abelian_heights_eq_lem_2806 : AbelianHeightsNs206 := by
  intro val_fld_2044 presentation G G' matrix_eq_zero_lem_168 h_eq_hyp_746 h_step_hyp_44092 g F _ A r c X m n σ law hσ hX h_step_hyp_28838 hsize h_step_hyp_17474 h_step_hyp_58606 P z hz hP
  obtain ⟨n₀, ρ, ω, PolynomialRingsNs712, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : MatrixLinearNs708 := MatrixLinearNs708.mk F r (Fin n₀) ρ hρ ω PolynomialRingsNs712 span closed Algebraic2
  have h_eq_hyp_4572 : ∀ Q y, c.SchemesCurvesNs798 Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).matrix_linear_ne_zero_lem_18
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have h_eq_hyp_3426 := ideal_iff_lem_104 hf h_eq_hyp_4572
  obtain ⟨cc, hexpr, hcc⟩ := h_eq_hyp_746 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := h_step_hyp_28838 P' Q' x y ((h_eq_hyp_3426 P').1 hP₁) ((h_eq_hyp_3426 Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize h_step_hyp_17474 h_step_hyp_58606
  rcases h_step_hyp_44092 S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (h_step_hyp_17474 i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((h_eq_hyp_3426 P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← h_eq_hyp_3426, ofMul_mul, map_add]
      exact hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
  · have h0 : S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = 0 := schemes_curves_eq_zero_lem_146 hΛ z
    rw [h0] at hz'
    refine .inr (polynomial_rings_le_lem_68 matrix_eq_zero_lem_168 (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => log_height_le_of_mvpoly_poly_lem (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => log_height_le_of_mvpoly_poly_lem (law j l))
      (discr_log_abs_le_lem_24 F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, coeffHeight (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abelian_heights_eq_lem_576 : IsCoreArithmeticEqPred514 := by
  intro val_fld_2044 cut presentation F _ A r c X hX
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := SchemesCurvesNs818.polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  have hsplit : ∀ y : Fin (r + 1) → Algebraic2, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using h_le_hyp_13238 i
  · rw [hsplit]
    constructor
    · rintro ⟨h_lt_hyp_1766, h_step_hyp_1906⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.CoreArithmeticNs62 Algebraic2, Q.ConvexMeasureNs74 y :=
        PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_lt_hyp_1766 ⟨o, hΛ o, ho⟩
      have hc : c.SchemesCurvesNs798 (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 h_step_hyp_1906⟩
    · rintro ⟨Q, hQ, h_le_hyp_3318⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.mvpoly_poly_iff_lem_6 hρ i, (hσ Q y hQ).1 h_le_hyp_3318⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete Algebraic2 _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound Algebraic2 _ _ x y hx' hy' j l hjl

end AbelianSetting
