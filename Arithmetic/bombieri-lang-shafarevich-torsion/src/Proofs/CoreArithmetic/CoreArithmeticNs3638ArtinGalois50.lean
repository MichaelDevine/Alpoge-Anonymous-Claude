import Proofs.CoreArithmetic.CoreArithmeticNs3638CoreArithmeticStruct238
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 CategoryTheory

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))}

private abbrev artinGaloisDef_50 (c : WittSubspaceNs1084 A.X (Fin m)) : SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem core_arithmetic_eq_lem_20760 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem core_arithmetic_eq_lem_23820 (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← core_arithmetic_eq_lem_20760, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem core_arithmetic_eq_lem_2624 : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem matrix_eq_lem_786 (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [core_arithmetic_eq_lem_20760]
  ring

private theorem matrix_linear_eq_zero_lem_214 (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem core_arithmetic_ne_zero_lem_604 (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem matrix_linear_ne_zero_lem_174 (Z : AbelianHeightsBoundsNs2 c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.mvpolyPolyDef_1202 a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem core_arithmetic_eq_lem_20862 (Z : AbelianHeightsBoundsNs2 c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have inf_place_fld_8 : κ ≠ 0 := by
    rintro rfl
    exact matrix_linear_ne_zero_lem_174 Z a (funext fun i => by simpa using h i)
  have hb : (artinGaloisDef_50 c).ArtinGaloisNs1958 (Z.cover b).artinGaloisDef_16 fun i => Z.form i a :=
    (SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) (Z.mvpolyPolyDef_1202 b)).2 ⟨Units.mk0 κ inf_place_fld_8, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact ArtinGaloisNs1088.ext (congrArg (·.left) (SchemesCurvesNs6.ArtinGaloisNs1958.ext (artinGaloisDef_50 c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.mvpolyPolyDef_1202 a) hb))

theorem schemes_curves_ne_zero_lem_88 (Z : AbelianHeightsBoundsNs2 c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.ConvexMeasureNs1152 σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := SchemesCurvesNs6.ArtinGaloisNs1958.map (artinGaloisDef_50 c) (σ : ℂ →+* ℂ) (Z.mvpolyPolyDef_1202 a)
  have k₂ : (artinGaloisDef_50 c).ArtinGaloisNs1958 (Z.cover a').artinGaloisDef_16 fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold AbelianHeightsBoundsNs2.ConvexMeasureNs1152 at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) (Z.mvpolyPolyDef_1202 a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem zmod_eq_lem_1160 (Z : AbelianHeightsBoundsNs2 c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, mvpoly_poly_eq_lem_4 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [matrix_linear_eq_zero_lem_214 l x, Complex.ofReal_neg] at e₁
  have e₂ := core_arithmetic_eq_lem_23820 (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem core_arithmetic_eq_lem_18184 (Z : AbelianHeightsBoundsNs2 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.artin_galois_prop_lem_18 i (a + l) = ex (4 * sym a l) * Z.artin_galois_prop_lem_18 i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_174 Z 0)
    have e₁ := zmod_eq_lem_1160 Z hχ' j l
    have e₂ := zmod_eq_lem_1160 Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, core_arithmetic_eq_lem_2624] at e₁
    rw [s₂, Complex.ofReal_zero, core_arithmetic_eq_lem_2624] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := zmod_eq_lem_1160 Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, zmod_eq_lem_1160 Z hχ' x (-a), core_arithmetic_ne_zero_lem_604]
  simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, fa, fb, matrix_eq_lem_786]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem core_arithmetic_exists_lem_634 (Z : AbelianHeightsBoundsNs2 c u k) (a : V (Fin g)) : ∃ i, Z.artin_galois_prop_lem_18 i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_174 Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_174 Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, Matrix.cons_val] at *
  simp_all

theorem core_arithmetic_eq_lem_4538 (Z : AbelianHeightsBoundsNs2 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.artin_galois_prop_lem_18 i a = μ * Z.artin_galois_prop_lem_18 i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_174 Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (matrix_linear_ne_zero_lem_174 Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_634 Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine core_arithmetic_eq_lem_20862 Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
