import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace MatrixLinearNs108

theorem abelian_heights_le_of_abs_lem (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (h_step_hyp_23764 : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have h_le_hyp_5626 : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 h_step_hyp_23764)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have matrix_linear_eq_lem_9940 : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 matrix_linear_eq_lem_9940 hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have h_le_hyp_5626 : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR h_le_hyp_5626]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_23764 hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have h_step_hyp_14068 : 0 ≤ R := by linarith
  have core_arithmetic_eq_lem_23628 : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_6070 h_step_hyp_14068]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h_step_hyp_14068 hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem integral_lt_lem_6 (Z : CoreArithmeticNs2644 K W N) (A A₁ : Submodule K W) :
    matrix_linear_le_lem_12 Z 0 A ⊤ = matrix_linear_le_lem_12 Z 0 A A₁ + matrix_linear_le_lem_12 Z 0 A₁ ⊤ := by
  simp only [matrix_linear_le_lem_12, map_sub, zero_mul, add_zero]
  ring

theorem matrix_linear_le_of_submodule_lem_96 (Z : CoreArithmeticNs2644 K W N) (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (A : Submodule K W) :
    0 ≤ matrix_linear_le_lem_12 Z 0 A ⊤ := by
  have := IsConvexMeasureExistsPred82.pos A
  simp only [matrix_linear_le_lem_12, map_sub, zero_mul, add_zero]
  linarith

theorem ideal_exists_of_prime_lem (hI : WittSubspaceNs16) (hF : WittSubspaceNs1036) (Z : CoreArithmeticNs2644 K W N) (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → matrix_linear_le_lem_12 Z 0 A A'' ≤ a * artinGaloisDef_56 A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * matrix_linear_le_lem_12 Z 0 A ⊤ := by
  have := IsConvexMeasureExistsPred82.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [matrix_linear_le_lem_12]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z IsConvexMeasureExistsPred82
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have h_finite_hyp_14 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ artinGaloisDef_56 A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt h_finite_hyp_14
    simp only [artinGaloisDef_56]
    linarith
  have h_ne_zero_hyp_1506 := matrix_linear_le_of_submodule_lem_96 Z IsConvexMeasureExistsPred82 A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < artinGaloisDef_56 A ⊤)
    linarith
  set R := artinGaloisDef_56 A (⊤ : Submodule K W) with h_eq_hyp_7114
  set G := matrix_linear_le_lem_12 Z 0 A ⊤ with h_step_hyp_17858
  set MatrixLinearNs650 : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < MatrixLinearNs650 := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / MatrixLinearNs650) with h_step_hyp_62146
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have h_le_hyp_6070 : η ≤ 1 := min_le_left _ _
  have h_le_hyp_11104 : η * MatrixLinearNs650 ≤ ε := by
    have : η ≤ ε / MatrixLinearNs650 := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, matrix_linear_eq_lem_5466, hμ, -, mvpoly_poly_ideal_exists_lem_42, hdisc⟩ := hF K W N Z IsConvexMeasureExistsPred82 A htop η hη
  have h_step_hyp_11482 : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have h_sum_hyp_234 : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ artinGaloisDef_56 A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt h_step_hyp_11482
    simp only [artinGaloisDef_56]
    linarith
  have hrR : artinGaloisDef_56 A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [h_eq_hyp_7114, artinGaloisDef_56]
    linarith
  have h_eq_hyp_6674 := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) mvpoly_poly_ideal_exists_lem_42
  have h_step_hyp_23764 : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [matrix_linear_eq_lem_5466] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have h_step_hyp_23864 : Z.B Z.H (Z.c A₁ - Z.c A) = μ * artinGaloisDef_56 A A₁ := by
    rw [← matrix_linear_eq_lem_5466]
    simp only [matrix_linear_le_lem_12, zero_mul, add_zero]
  rw [h_step_hyp_23864] at hidx
  have hx : Z.B Z.H Z.H * artinGaloisDef_56 A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * artinGaloisDef_56 A A₁) ^ 2 := by
    simp only [matrix_linear_eq_lem_10600] at hdisc
    nlinarith
  have hg0 := matrix_linear_le_of_submodule_lem_96 Z IsConvexMeasureExistsPred82 A₁
  have h_step_hyp_29896 : G = μ * artinGaloisDef_56 A A₁ + matrix_linear_le_lem_12 Z 0 A₁ ⊤ := by
    rw [h_step_hyp_17858, integral_lt_lem_6 Z A A₁, matrix_linear_eq_lem_5466]
  have key := abelian_heights_le_of_abs_lem (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (artinGaloisDef_56 A A₁) R G
    (matrix_linear_le_lem_12 Z 0 A₁ ⊤) hη h_le_hyp_6070 ha hr1 hrR h_step_hyp_29896 hg0 h_step_hyp_23764 hμ hx h_eq_hyp_6674
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end MatrixLinearNs108

theorem MatrixLinearNs108 : PolynomialRingsNs1688 := by
  intro hI hF K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82 A a hA
  exact MatrixLinearNs108.ideal_exists_of_prime_lem hI hF Z IsConvexMeasureExistsPred82 _ A rfl a hA

end Arithmetic2.Parshin.CombinatoricsGraphNs
