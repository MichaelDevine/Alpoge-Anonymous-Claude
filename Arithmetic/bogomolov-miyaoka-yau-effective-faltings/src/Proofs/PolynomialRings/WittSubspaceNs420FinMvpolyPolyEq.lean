import Proofs.PolynomialRings.WittSubspaceNs420FinSchemesCurvesNs6

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial Arithmetic2.V.EffectiveForm

namespace Data2

variable {ι κ μ ν F : Type} [Field F] (D : Data2 ι κ μ ν F)

def mvpoly_poly_eq_lem_28 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [abelian_heights_le_lem_14, den, ha, hb]⟩

def sum_eq_lem_32 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [abelian_heights_le_lem_14, den, hk, hb]⟩

theorem polynomial_rings_ne_zero_lem_470 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.mvpoly_poly_eq_lem_28 a b ha hb) = D.y a / D.y b := by
  simp [x, mvpoly_poly_eq_lem_28, abelian_heights_le_lem_14, den]

theorem polynomial_rings_eq_lem_6730 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.sum_eq_lem_32 j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, sum_eq_lem_32, abelian_heights_le_lem_14, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c)) {g : ℕ}
  (V : D.T → F) (hV : IsMatrixDerivSumEqZeroPred g D.x V) (hrel : ∀ l, Bounded2 g (D.rel l))
include hom hV hrel

theorem polynomial_rings_eq_lem_1978 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.mvpoly_poly_eq_lem_28 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.tangent_2 hom V hV hrel (D.mvpoly_poly_eq_lem_28 a b ha hb)
  rw [show (D.mvpoly_poly_eq_lem_28 a b ha hb).1 = .inl (a, b) from rfl, show D.abelian_heights_le_lem_14 (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, deriv_eq_lem_702, deriv_eq_lem_702, aeval_X, aeval_X] at h
  exact h

theorem polynomial_rings_eq_lem_3508 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.sum_eq_lem_32 j k b hk hb) / D.x (D.sum_eq_lem_32 j k b hk hb) =
      derivDef_6 D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.tangent_2 hom V hV hrel (D.sum_eq_lem_32 j k b hk hb)
  rw [show (D.sum_eq_lem_32 j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.abelian_heights_le_lem_14 (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := mvpoly_poly_abs_eq_lem_56 D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.polynomial_rings_eq_lem_6730, h]
  field_simp

theorem polynomial_rings_eq_zero_lem_172 : D.convexMeasureDef_8 V D.b₀ = 0 := by
  have h := D.polynomial_rings_eq_lem_1978 hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.polynomial_rings_eq_zero_lem_330 V _ D.hb₀]
  have e : D.artin_galois_eq_lem_56 D.b₀ D.hb₀ = D.mvpoly_poly_eq_lem_28 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem IsCoreArithmeticExistsPred22 (coeff_ne_zero_of_val_lem : ∃ a, D.convexMeasureDef_8 V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((IsInfPlaceFinPlaceLogHeightMemPred w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          IsInfPlaceFinPlaceLogHeightMemPred w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set CoreArithmeticNs2740 : κ → F := fun j => derivDef_6 D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : IsInfPlaceFinPlaceLogHeightMemPred w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (CoreArithmeticNs2740 j)) := rfl
  have abs_sum_le_lem_246 : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.convexMeasureDef_8 V D.b₀ = 0
    rw [D.polynomial_rings_eq_zero_lem_172 hom V hV hrel, mul_zero]
  have h_step_hyp_30824 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.convexMeasureDef_8 V a = 0
    rw [D.mvpoly_poly_eq_zero_lem_186 V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := core_arithmetic_eq_lem_7230 a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have coreArithmeticDef_352 := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -coreArithmeticDef_352 + D.y b * abs_sum_le_lem_246
    have h_padic_val_finrank_le_hyp : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have matrixLinearDef_800 := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination matrixLinearDef_800 + D.y a * h_padic_val_finrank_le_hyp
    have h_padic_val_le_hyp_4 : D.y D.b₀ * D.convexMeasureDef_8 V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp h_padic_val_le_hyp_4).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (CoreArithmeticNs2740 j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have h_sum_hyp_320 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => h_sum_hyp_320 (by simp only [hS1, h, h_step_hyp_30824 a h]; ring)
    have hVl : V (D.mvpoly_poly_eq_lem_28 a b hya hyb) = S1 a := D.polynomial_rings_eq_lem_1978 hom V hV hrel a b hya hyb
    have hVx : V (D.mvpoly_poly_eq_lem_28 a b hya hyb) = V (D.mvpoly_poly_eq_lem_28 a b hya hyb) / D.x (D.mvpoly_poly_eq_lem_28 a b hya hyb) *
        D.x (D.mvpoly_poly_eq_lem_28 a b hya hyb) := (div_mul_cancel₀ _ (D.polynomial_rings_ne_zero_lem_8 _)).symm
    have hV0 : V (D.mvpoly_poly_eq_lem_28 a b hya hyb) ≠ 0 := by rw [hVl]; exact h_sum_hyp_320
    refine ⟨D.mvpoly_poly_eq_lem_28 a b hya hyb, w.pos (div_ne_zero hV0 (D.polynomial_rings_ne_zero_lem_8 _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.polynomial_rings_ne_zero_lem_470, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (CoreArithmeticNs2740 j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (CoreArithmeticNs2740 j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.sum_eq_lem_32 j (k j) b hpj hyb) / D.x (D.sum_eq_lem_32 j (k j) b hpj hyb) = CoreArithmeticNs2740 j :=
      D.polynomial_rings_eq_lem_3508 hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (CoreArithmeticNs2740 j) := hA.trans_le hle
    refine ⟨D.sum_eq_lem_32 j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end Data2

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
