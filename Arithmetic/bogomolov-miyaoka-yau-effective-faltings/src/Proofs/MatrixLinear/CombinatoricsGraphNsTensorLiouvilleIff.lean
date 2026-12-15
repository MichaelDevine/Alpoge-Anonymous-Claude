import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace MatrixLinearNs72

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma tensor_liouville_iff_of_ideal_lem {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have h_step_hyp_61424 : 0 < X := by nlinarith
    have h_lt_hyp_1032 : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos h_step_hyp_61424 (by linarith))
    have h_le_hyp_6070 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have h_step_hyp_33804 : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h_step_hyp_33804
    have := h _ h_lt_hyp_1032
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_6070 (mul_nonneg hM h_lt_hyp_1032.le)]

lemma matrix_linear_le_lem_1114 {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (matrix_linear_exists_lem_1318 : 0 ≤ t) (core_arithmetic_eq_lem_1284 : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have h_le_hyp_8432 : 0 ≤ r1 := matrix_linear_exists_lem_1318.trans core_arithmetic_eq_lem_1284
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB h_le_hyp_8432, mul_le_mul_of_nonneg_left h1 matrix_linear_exists_lem_1318,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma matrix_linear_le_lem_778 {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (norm_le_lem_480 : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB norm_le_lem_480.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma polynomial_rings_eq_lem_56 {P P0 r1 r2 R C X d1 d2 matrixDerivDef_4 E : ℝ} (hP0 : 0 < P0) (h_eq_hyp_7050 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (norm_le_lem_480 : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (coreArithmeticDef_2274 : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + matrixDerivDef_4)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * matrixDerivDef_4 ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have h_step_hyp_14068 : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have h_le_hyp_12966 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le h_eq_hyp_7050
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right h_eq_hyp_7050 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * matrixDerivDef_4 := by
      rw [coreArithmeticDef_2274]; ring
    have mvpoly_poly_eq_lem_1986 : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have polynomial_rings_eq_lem_4406 : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 hCE)
    nlinarith

lemma finrank_le_lem_280 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma convex_measure_le_lem_1960 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ artinGaloisDef_56 A B := by
  unfold artinGaloisDef_56; linarith [finrank_le_lem_280 hf h]

lemma core_arithmetic_le_lem_2348 (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    artinGaloisDef_56 A B ≤ artinGaloisDef_56 A C := by
  unfold artinGaloisDef_56; linarith [finrank_le_lem_280 hf h]

lemma submodule_exists_lem_80 (A B C : Submodule K W) : artinGaloisDef_56 A C = artinGaloisDef_56 A B + artinGaloisDef_56 B C := by
  unfold artinGaloisDef_56; ring

lemma matrix_linear_eq_zero_of_submodule_lem_26 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, artinGaloisDef_56 A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold artinGaloisDef_56; push_cast [hm]; ring

lemma matrix_linear_eq_of_submodule_lem_70 (Z : CoreArithmeticNs2644 K W N) (s : ℝ) (A B C : Submodule K W) :
    matrix_linear_le_lem_12 Z s A C = matrix_linear_le_lem_12 Z s A B + matrix_linear_le_lem_12 Z s B C := by
  simp only [matrix_linear_le_lem_12, map_sub]; ring

lemma matrix_linear_eq_lem_3924 {Z : CoreArithmeticNs2644 K W N} (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [IsConvexMeasureExistsPred82.symm y x]; ring

lemma matrix_linear_eq_of_submodule_lem_96 (Z : CoreArithmeticNs2644 K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * matrix_linear_le_lem_12 Z s A B - b * matrix_linear_le_lem_12 Z s B C := by
  simp only [matrix_linear_le_lem_12, map_sub, map_smul, Rat.smul_def]; ring

lemma matrix_linear_eq_of_submodule_lem_94 {Z : CoreArithmeticNs2644 K W N} (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = artinGaloisDef_56 B C) (hb : (b : ℝ) = artinGaloisDef_56 A B) :
    artinGaloisDef_56 A B * artinGaloisDef_56 B C * matrix_linear_eq_lem_10600 Z A C = (artinGaloisDef_56 A B + artinGaloisDef_56 B C) * artinGaloisDef_56 B C * matrix_linear_eq_lem_10600 Z A B +
      (artinGaloisDef_56 A B + artinGaloisDef_56 B C) * artinGaloisDef_56 A B * matrix_linear_eq_lem_10600 Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [matrix_linear_eq_lem_3924 IsConvexMeasureExistsPred82, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : artinGaloisDef_56 A C = artinGaloisDef_56 A B + artinGaloisDef_56 B C := submodule_exists_lem_80 A B C
  simp only [matrix_linear_eq_lem_10600, hc, hr, map_add, LinearMap.add_apply]
  rw [IsConvexMeasureExistsPred82.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma matrix_linear_le_of_submodule_lem_90 (Z : CoreArithmeticNs2644 K W N) (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (h_step_hyp_46682 : A ≤ A') (core_arithmetic_eq_lem_7230 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      artinGaloisDef_56 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ artinGaloisDef_56 A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * matrix_linear_eq_lem_10600 Z A A' ≤ 0 := by
  have hb := IsConvexMeasureExistsPred82.prop_fld_1808 A A' h_step_hyp_46682 core_arithmetic_eq_lem_7230
  have hd : matrix_linear_eq_lem_10600 Z A A' ≤ 0 := by unfold matrix_linear_eq_lem_10600; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1, IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma matrix_linear_eq_lem_192 (Z : CoreArithmeticNs2644 K W N) (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → artinGaloisDef_56 A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → artinGaloisDef_56 A A' * matrix_linear_le_lem_12 Z s A A'' ≤ artinGaloisDef_56 A A'' * matrix_linear_le_lem_12 Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * matrix_linear_eq_lem_10600 Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (h_step_hyp_46682 : A ≤ A')
    (hr : artinGaloisDef_56 A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → artinGaloisDef_56 A A' * matrix_linear_le_lem_12 Z s A A'' ≤ artinGaloisDef_56 A A'' * matrix_linear_le_lem_12 Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * matrix_linear_eq_lem_10600 Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := IsConvexMeasureExistsPred82.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have h_lt_hyp_894 : 0 ≤ artinGaloisDef_56 A A' := convex_measure_le_lem_1960 hf h_step_hyp_46682
  by_cases core_arithmetic_eq_lem_7230 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      artinGaloisDef_56 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ artinGaloisDef_56 A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := matrix_linear_le_of_submodule_lem_90 Z IsConvexMeasureExistsPred82 hs h_step_hyp_46682 core_arithmetic_eq_lem_7230
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨PolynomialRingsNs498, h_eq_hyp_4474, h_mem_hyp_168, h_ne_zero_hyp_652⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      artinGaloisDef_56 A A' * Z.B Z.f (Z.c B - Z.c A) - artinGaloisDef_56 A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      artinGaloisDef_56 A A' * matrix_linear_le_lem_12 Z t A B - artinGaloisDef_56 A B * matrix_linear_le_lem_12 Z t A A' := ⟨_, fun _ _ => rfl⟩
  have matrixLinearDef_1242 : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [matrix_linear_le_lem_12]; ring
  have h_eq_hyp_4850 : 0 < e1 PolynomialRingsNs498 := by rw [he1]; linarith
  obtain ⟨C0, val_fld_5594⟩ := IsConvexMeasureExistsPred82.bound
  obtain ⟨LinearRecurrenceNatNs8, h_le_hyp_4082, h_mvpoly_poly_ne_zero_hyp_6⟩ : ∃ LinearRecurrenceNatNs8 : ℝ, 0 ≤ LinearRecurrenceNatNs8 ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ LinearRecurrenceNatNs8 := by
    refine ⟨max (artinGaloisDef_56 A A' * (C0 - Z.B Z.f (Z.c A)) + artinGaloisDef_56 A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := convex_measure_le_lem_1960 hf h1
    have hr1 : artinGaloisDef_56 A B ≤ artinGaloisDef_56 A A' := core_arithmetic_le_lem_2348 hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (val_fld_5594 B) (Z.B Z.f (Z.c A))) h_lt_hyp_894,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 PolynomialRingsNs498) / e1 PolynomialRingsNs498, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 PolynomialRingsNs498 h_eq_hyp_4474 h_mem_hyp_168
    rw [matrixLinearDef_1242 t PolynomialRingsNs498] at this
    rw [le_div_iff₀ h_eq_hyp_4850]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have h_le_hyp_7006 : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [matrixLinearDef_1242 s B] at this; rw [matrixLinearDef_1242 (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [matrixLinearDef_1242 t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [matrixLinearDef_1242 (sSup S) B]; linarith
  have h_ne_zero_hyp_1010 : 0 ≤ sSup S := hs.trans hs1
  refine tensor_liouville_iff_of_ideal_lem hM hδ fun η hη => ?_
  have ht : 0 < η / (LinearRecurrenceNatNs8 + 1) := div_pos hη (by linarith)
  have h_step_hyp_48720 : η / (LinearRecurrenceNatNs8 + 1) * LinearRecurrenceNatNs8 ≤ η := by
    have : η / (LinearRecurrenceNatNs8 + 1) * (LinearRecurrenceNatNs8 + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (LinearRecurrenceNatNs8 + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, val_fld_2436, h_ne_zero_hyp_872⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [matrixLinearDef_1242 (sSup S) B]; rw [matrixLinearDef_1242 _ B] at h_ne_zero_hyp_872
    linarith [mul_le_mul_of_nonneg_left (h_mvpoly_poly_ne_zero_hyp_6 B hB1 val_fld_2436) ht.le]
  have hhi : x (sSup S) B ≤ δ := h_le_hyp_7006 B hB1 val_fld_2436
  obtain ⟨n1, hn1, h_step_hyp_50006⟩ := matrix_linear_eq_zero_of_submodule_lem_26 hf hB1
  obtain ⟨polynomial_rings_not_lem_24, hn2, h_step_hyp_57270⟩ := matrix_linear_eq_zero_of_submodule_lem_26 hf val_fld_2436
  have hr1 : 1 ≤ artinGaloisDef_56 A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := h_step_hyp_50006 h0
      subst hAB
      rw [hx] at h_ne_zero_hyp_872
      simp [matrix_linear_le_lem_12, artinGaloisDef_56] at h_ne_zero_hyp_872
      linarith
    · rw [hn1]; exact_mod_cast h0
  have norm_le_lem_480 : 1 ≤ artinGaloisDef_56 B A' := by
    rcases Nat.eq_zero_or_pos polynomial_rings_not_lem_24 with h0 | h0
    · exfalso
      have hAB := h_step_hyp_57270 h0
      subst hAB
      rw [hx, sub_self] at h_ne_zero_hyp_872
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : artinGaloisDef_56 A A' = artinGaloisDef_56 A B + artinGaloisDef_56 B A' := submodule_exists_lem_80 A B A'
  have h_step_hyp_30224 : matrix_linear_le_lem_12 Z (sSup S) A A' = matrix_linear_le_lem_12 Z (sSup S) A B + matrix_linear_le_lem_12 Z (sSup S) B A' :=
    matrix_linear_eq_of_submodule_lem_70 Z _ A B A'
  have h_step_hyp_56588 := hlo
  rw [hx, hsplit, h_step_hyp_30224] at h_step_hyp_56588
  have h_eq_hyp_1618 := hhi
  rw [hx, hsplit, h_step_hyp_30224] at h_eq_hyp_1618
  have ih1 := ih (sSup S) (δ + η) h_ne_zero_hyp_1010 (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := h_le_hyp_7006 B' h1 (h2.trans val_fld_2436)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact matrix_linear_le_lem_1114 (by linarith) (convex_measure_le_lem_1960 hf h1) (core_arithmetic_le_lem_2348 hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) h_ne_zero_hyp_1010 (by linarith) B A' val_fld_2436 (by linarith)
    (fun B' h1 h2 => by
      have := h_le_hyp_7006 B' (hB1.trans h1) h2
      rw [hx, hsplit, h_step_hyp_30224, matrix_linear_eq_of_submodule_lem_70 Z _ A B B', submodule_exists_lem_80 A B B'] at this
      have hu1 : artinGaloisDef_56 B B' ≤ artinGaloisDef_56 B A' := core_arithmetic_le_lem_2348 hf h2
      exact matrix_linear_le_lem_778 (by linarith) (by linarith) (convex_measure_le_lem_1960 hf h1) hu1 hδ hη.le this h_step_hyp_56588)
  have ha : ((polynomial_rings_not_lem_24 : ℚ) : ℝ) = artinGaloisDef_56 B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = artinGaloisDef_56 A B := by rw [hn1]; push_cast; rfl
  have coreArithmeticDef_2274 := matrix_linear_eq_of_submodule_lem_94 IsConvexMeasureExistsPred82 A B A' (polynomial_rings_not_lem_24 : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) h_ne_zero_hyp_1010 ((polynomial_rings_not_lem_24 : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [matrix_linear_eq_of_submodule_lem_96 Z A B A' (sSup S) (polynomial_rings_not_lem_24 : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (artinGaloisDef_56 B A' * matrix_linear_le_lem_12 Z (sSup S) A B - artinGaloisDef_56 A B * matrix_linear_le_lem_12 Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine polynomial_rings_eq_lem_56 (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 norm_le_lem_480 (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact coreArithmeticDef_2274

end MatrixLinearNs72

theorem MatrixLinearNs72 : IsMatrixLinearEqPred134 := by
  intro hI K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z IsConvexMeasureExistsPred82
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' h_step_hyp_46682 hr _ => ?_⟩
    have hr0 : artinGaloisDef_56 A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (MatrixLinearNs72.convex_measure_le_lem_1960 IsConvexMeasureExistsPred82.fin h_step_hyp_46682)
    have := MatrixLinearNs72.matrix_linear_le_of_submodule_lem_90 Z IsConvexMeasureExistsPred82 hs h_step_hyp_46682 (fun B h1 h2 => by
      have hB : artinGaloisDef_56 A B = 0 :=
        le_antisymm (hr0 ▸ MatrixLinearNs72.core_arithmetic_le_lem_2348 IsConvexMeasureExistsPred82.fin h2) (MatrixLinearNs72.convex_measure_le_lem_1960 IsConvexMeasureExistsPred82.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, h_mem_hyp_258⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' h_step_hyp_46682 hr hyp =>
      MatrixLinearNs72.matrix_linear_eq_lem_192 Z IsConvexMeasureExistsPred82 he hidx r C hC h_mem_hyp_258 s δ hs hδ A A' h_step_hyp_46682 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end Arithmetic2.Parshin.CombinatoricsGraphNs
