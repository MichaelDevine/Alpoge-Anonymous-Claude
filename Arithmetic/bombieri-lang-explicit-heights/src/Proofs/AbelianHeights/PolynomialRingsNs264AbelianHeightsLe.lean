module
public import Proofs.ArtinGalois.AbelianHeightsNs32MatrixLinear1460
public import Proofs.PolynomialRings.AbelianHeightsNs32AbelianHeights178

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518

namespace AbelianHeightsNs32

theorem abelian_heights_le_lem_486 {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem abelian_heights_le_lem_446 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem submoduleDef_2 {G : ℕ → ℕ} (hS : Lang.IsMvpolyPolyLogHeightExistsPred46 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : IsWittSubspaceLePred192 g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Bounded2 (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
        Exceptional (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (abelian_heights_prop_lem_648 (by omega) hf.1) hind
    (fun i => polynomial_rings_prop_lem_1580 (polynomial_rings_ne_zero_lem_134 hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem schemes_curves_exists_lem_136 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := abelian_heights_le_lem_1082 hG (2 * g)
  have h2 := abelian_heights_le_lem_596 hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem abelian_heights_prop_lem_466 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang.IsMvpolyPolyLogHeightExistsPred46 G)
    (hV : IsWittSubspaceEqPred666 G) : LangVojtaWith G' := by
  intro g P T m f h_step_hyp_48964 h_step_hyp_39358 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := submoduleDef_2 hS h_step_hyp_48964 hind
  obtain ⟨g', hg', hgg', h_le_hyp_14108⟩ := schemes_curves_exists_lem_136 hL.1 g
  have ideal_iff_lem_88 : m ≤ g := by have := h_step_hyp_48964.2.1; omega
  obtain ⟨e1, e2, -, -, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := core_arithmetic_le_lem_104 (d := finrank ℚ F) hL ideal_iff_lem_88 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (abelian_heights_prop_lem_178 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (polynomial_rings_prop_lem_1628 hgg' h_step_hyp_48964) (polynomial_rings_prop_lem_1060 hgg' h_step_hyp_39358)
      (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_14108 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (abelian_heights_prop_lem_178 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := abelian_heights_le_lem_1082 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (abelian_heights_le_lem_486 (G' g) hA (abelian_heights_le_lem_446 P y) hX hY (by exact_mod_cast matrix_linear_eq_lem_8308)).trans ?_
  have h_le_hyp_4022 := discr_log_abs_le_lem_36 F
  have h_finrank_le_hyp_76 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast core_arithmetic_eq_lem_18972
  have h7 := mul_le_mul_of_nonneg_right h_finrank_le_hyp_76 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h_dvd_hyp_98 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le h_le_hyp_4022
  nlinarith

theorem abelian_heights_prop_lem_612 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang.IsMvpolyPolyLogHeightExistsPred46 G)
    (hV : IsMvpolyPolyLogHeightLePred6 G) : IsWittSubspaceEqPred1030 G' := by
  intro g P T m f h_step_hyp_48964 h_step_hyp_39358 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := submoduleDef_2 hS h_step_hyp_48964 hind
  obtain ⟨g', hg', hgg', h_le_hyp_14108⟩ := schemes_curves_exists_lem_136 hL.1 g
  have ideal_iff_lem_88 : m ≤ g := by have := h_step_hyp_48964.2.1; omega
  obtain ⟨-, -, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := core_arithmetic_le_lem_104 (d := finrank ℚ F) hL ideal_iff_lem_88 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (abelian_heights_prop_lem_178 (show G (2 * g) ≤ wittSubspaceDef_390 G' g (finrank ℚ F) from matrix_linear_eq_lem_9940) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (polynomial_rings_prop_lem_1628 hgg' h_step_hyp_48964) (polynomial_rings_prop_lem_1060 hgg' h_step_hyp_39358)
      (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_14108 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (abelian_heights_prop_lem_178 (show wittSubspaceDef_390 G g' (finrank ℚ F) ≤ wittSubspaceDef_390 G' g (finrank ℚ F) from matrix_linear_eq_lem_662) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := abelian_heights_le_lem_1082 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (abelian_heights_le_lem_486 (G' g) hA (abelian_heights_le_lem_446 P y) hX hY (by exact_mod_cast matrix_linear_eq_lem_8308)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (discr_log_abs_le_lem_36 F) (Nat.cast_nonneg _)
  have h_le_hyp_702 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast matrix_linear_eq_lem_8308
  have h_finrank_le_hyp_76 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast core_arithmetic_eq_lem_18972
  have h7 := mul_le_mul_of_nonneg_right h_le_hyp_702 hd
  nlinarith

end AbelianHeightsNs32

open AbelianHeightsNs32

theorem abelian_heights_eq_lem_2846 : AbelianHeightsNs368 := fun _ _ hL hS => ⟨abelian_heights_prop_lem_466 hL hS, abelian_heights_prop_lem_612 hL hS⟩

end Arithmetic2.PolynomialRingsNs264
