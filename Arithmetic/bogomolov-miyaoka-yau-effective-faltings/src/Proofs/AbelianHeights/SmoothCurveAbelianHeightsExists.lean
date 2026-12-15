import Proofs.CoreArithmetic.CurveHeightsCombinatoricsGraphNs350
import Proofs.PolynomialRings.SmoothCurvePlaneGenus
import Proofs.AbelianHeights.SmoothCurvePolynomialRingsLe
import Proofs.SchemesCurves.SmoothCurveAmple

namespace Arithmetic2.SmoothCurve
open Module NumberField Height

theorem abelian_heights_exists_lem_190 {g n : ℕ} (h : ∀ s, g + n ≤ s → ∃ B, IsFinrankLtPred g n s (1 / (s + 1)) B) (d : ℕ) (ε : ℝ)
    (hε : ε > 0) : ∃ B, IsFinrankLtPred g n d ε B := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (k + g + n + d) (by omega)
  refine ⟨B, fun F E _ _ _ _ _ P σ S deg gen good m hm t s a s' a' h₁ h₂ h₃ h₄ =>
    (hB F E P σ S (by omega) gen good m hm t s a s' a' h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_68 S ?_ le_rfl) (by positivity))⟩
  refine add_le_add_right (le_trans ?_ hk.le) _
  gcongr
  omega

theorem SmallModel.irreducible {A : ℕ → ℕ} (h : SmallModel A) {g : ℕ} (two : 2 ≤ g) : IsMvpolyPolyFinrankExistsPred4 g := fun d => by
  refine ⟨8 * g - 8, d * ∑ e ∈ Finset.range (d + 1), (A (g + e) : ℝ), fun F _ _ C S deg gen good => ?_⟩
  obtain ⟨z, G, top, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, zero, le, small⟩ := gen ▸ h F C S (gen ▸ two) good
  refine ⟨z, G, ⟨top, complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero, zero, le⟩, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, le_trans ?_ (polynomial_rings_le_lem_68 S (a := finrank ℚ F * A (g + finrank ℚ F))
    (B := finrank ℚ F * A (g + finrank ℚ F)) ?_ ?_)⟩
  · have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
    have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    simp only [AbcStatement.ht, ← Finset.sum_div, CurveReduction.conductorSize] at small
    rw [div_le_iff₀ (by positivity)] at small
    refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold bound
    ring
  all_goals
    gcongr
    exact Finset.single_le_sum (f := fun e => (A (g + e) : ℝ)) (fun _ _ => by positivity) (by simp; omega)

theorem abelian_heights_le_lem_728 {x e a b y : ℝ} (he : 0 < e) (hb : 0 ≤ b) (hy : 1 ≤ y) (h : x / e ≤ a * y + b) :
    x ≤ e * (a + b) * y := by
  rw [div_le_iff₀ he] at h
  nlinarith [mul_nonneg he.le (mul_nonneg hb (sub_nonneg.2 hy))]

theorem abelian_heights_prop_of_mvpoly_poly_lem_62 (p : PlaneGenus) {a b : ℕ → ℕ → ℝ} (pos : ∀ n e, 0 ≤ a n e ∧ 0 ≤ b n e) (h : ∀ (d δ : ℕ) (K : Type)
    [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ), finrank ℚ K = d →
    G.totalDegree ≤ δ → PlaneModel.HasLargeHeight (G.map i) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K,
    MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ a δ d * (1 + H + Real.log |(discr K : ℝ)|) + b δ d) :
    IsWittSubspaceExistsPred214 := fun d n => by
  refine ⟨∑ e ∈ Finset.range (d + 1), e * (a n e + b n e), fun E _ _ i G C z P deg two CombinatoricsGraphNs350 complex_analytic_eq_zero_of_mvpoly_poly_lem_12 tr zero j => ?_⟩
  have one : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have D : 0 ≤ Real.log |(discr E : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have H : 0 ≤ logHeightSuppCoeffDef G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have e : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
  have top := CombinatoricsGraphNs350.1
  rw [← e, Matrix.range_cons_cons_empty] at top
  have le : G.totalDegree ≤ n := by
    simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ i.injective] using CombinatoricsGraphNs350.2.2.2
  have := h _ n E i G (logHeightSuppCoeffDef G) rfl le ((p _).2 ⟨complex_analytic_eq_zero_of_mvpoly_poly_lem_12, C, _, _, tr, top, e.symm ▸ CombinatoricsGraphNs350.2.2.1, two⟩)
    (fun m => (div_le_self (zero_le_logHeight₁ _) one).trans (by
      by_cases hm : m ∈ G.support
      · exact Finset.single_le_sum (f := fun m => logHeight₁ (G.coeff m)) (fun _ _ => zero_le_logHeight₁ _) hm
      · simpa [MvPolynomial.notMem_support_iff.1 hm] using H)) P zero j
  refine (abelian_heights_le_lem_728 (by positivity) (pos _ _).2 (by linarith) this).trans (mul_le_mul ?_ (by linarith)
    (by linarith) (Finset.sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)))
  exact Finset.single_le_sum (f := fun k : ℕ => k * (a n k + b n k))
    (fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)) (by simp; omega)

theorem abelian_heights_prop_lem_310 (w : IsSchemesCurvesExistsPred164) (primeDef_50 : FinrankStruct100) (lines : IsSchemesCurvesExistsPred158) (h_step_hyp_45638 : IsSchemesCurvesExistsPred106)
    (scheme_eq_lem_200 : SchemesCurvesNs304) (h : Heights) {A : ℕ → ℕ} (s : SmallModel A) (p : PlaneGenus) (g n : ℕ)
    (core_arithmetic_eq_lem_24464 : 2 < 2 * g + n) : IsSchemesCurvesExistsPred102 g n := by
  have le (s : ℕ) : (1 + 1 / (s + 1) : ℝ) ≤ 1 + 1 :=
    add_le_add_right (div_le_one_of_le₀ (by simp) (by positivity)) _
  obtain rfl | pos := g.eq_zero_or_pos
  · obtain ⟨a, b⟩ := lines n (by omega)
    exact w 0 n (abelian_heights_exists_lem_190 fun s hs => ⟨_, a s _ _ ((h s).1 n (by omega))⟩) (b fun d =>
      ⟨_, fun F E _ _ _ _ _ P u f α S deg a b c => ((h (n + d)).1 n (by omega) F E P u f α S (by omega) a b c).trans
        (polynomial_rings_le_lem_68 S ((le _).trans_eq one_add_one_eq_two) le_rfl)⟩)
  refine w g n (abelian_heights_exists_lem_190 fun s hs => ⟨_, primeDef_50 g n s _ _ pos (((h s).2 g pos).2 n hs).1⟩) ?_
  obtain rfl | two : g = 1 ∨ 2 ≤ g := by omega
  · refine h_step_hyp_45638 n fun d => ⟨MilnorWood.nestedBound 23 (1 + n + d), fun F _ _ P j I S deg a b c e f => ?_⟩
    obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      (((h (1 + n + d)).2 1 pos).2 n (by omega)).1 F P j I S (by omega) a b c e f
    exact ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_68 S (le _) le_rfl) (Nat.cast_nonneg _))⟩
  · exact scheme_eq_lem_200 g n two (s.irreducible two) (abelian_heights_prop_of_mvpoly_poly_lem_62 p (fun _ _ => ⟨by positivity, by positivity⟩)
      CurveHeights.CombinatoricsGraphNs350)

def DivisorForms : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → IsFinrankLtPred 0 n s (1 / (s + 1)) (MilnorWood.nestedBound 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → IsFinrankLtPred g n s (1 / (s + 1)) (MilnorWood.nestedBound 23 s + 4 * s)

theorem abelian_heights_eq_lem_2214 (primeDef_50 : FinrankStruct100) (lines : IsSchemesCurvesExistsPred158) (h : Heights) : DivisorForms := fun s n =>
  ⟨fun two le => (lines n two).1 s _ _ ((h s).1 n le), fun g pos le => primeDef_50 g n s _ _ pos (((h s).2 g pos).2 n le).1⟩

end Arithmetic2.SmoothCurve
