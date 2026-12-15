module
public import Proofs.SchemesCurves.AbelianHeightsMatrixExistsPred242

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Filter Topology

private theorem matrix_iff_of_mvpoly_poly_lem_2 {g M : ℕ} (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :
    P ∈ mvpolyPolyIdealDef_90 g M ↔
      ∀ (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → eval (s • matrixDef_668 M τ) P = 0 := by
  have key : ∀ σ : ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ},
      mvpolyPolyMatrixDef_18 g M P σ = eval (σ.1 • matrixDef_668 M σ.2.1) P := by
    intro σ
    induction P using MvPolynomial.induction_on with
    | C a => simp [mvpolyPolyMatrixDef_18]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp =>
      rw [map_mul, Pi.mul_apply, hp]
      simp [mvpolyPolyMatrixDef_18]
  rw [mvpolyPolyIdealDef_90, RingHom.mem_ker]
  constructor
  · intro h s τ hτ
    rw [← key ⟨s, ⟨τ, hτ⟩⟩]
    exact congrFun h ⟨s, ⟨τ, hτ⟩⟩
  · intro h
    funext σ
    rw [key]
    exact h σ.1 σ.2.1 σ.2.2

private theorem matrix_eq_lem_2674 (g : ℕ) :
    Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
  rw [h]
  exact PosDef.one

private def zmodZmodDef_22 {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (x : Fin g → ℝ) : ℝ :=
  x ⬝ᵥ (τ.map Complex.im *ᵥ x) + t.re * (x ⬝ᵥ (Δ.map Complex.im *ᵥ x)) +
    t.im * (x ⬝ᵥ (Δ.map Complex.re *ᵥ x))

private def IsMatrixAbsMatrixLtPred {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {t | ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < zmodZmodDef_22 τ Δ t x}

variable {g : ℕ}

private theorem matrix_linear_eq_of_matrix_lem_28 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • Δ).map Complex.im =
      τ.map Complex.im + t.re • Δ.map Complex.im + t.im • Δ.map Complex.re := by
  ext i j
  simp [Complex.mul_im]
  ring

private theorem matrix_linear_eq_of_matrix_lem_476 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (x : Fin g → ℝ) :
    x ⬝ᵥ ((τ + t • Δ).map Complex.im *ᵥ x) = zmodZmodDef_22 τ Δ t x := by
  rw [matrix_linear_eq_of_matrix_lem_28]
  simp [zmodZmodDef_22, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem matrix_linear_eq_of_matrix_lem_1350 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (c : ℝ)
    (x : Fin g → ℝ) : zmodZmodDef_22 τ Δ t (c • x) = c ^ 2 * zmodZmodDef_22 τ Δ t x := by
  simp only [zmodZmodDef_22, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem matrix_linear_mem_of_matrix_lem_72 {τ Δ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (h : Siegel (τ + t • Δ)) : t ∈ IsMatrixAbsMatrixLtPred τ Δ := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [← matrix_linear_eq_of_matrix_lem_476]
  simpa using h.2.dotProduct_mulVec_pos hx0

private theorem matrix_linear_prop_of_matrix_lem_228 {τ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hΔ : Δ.IsSymm) {t : ℂ} (ht : t ∈ IsMatrixAbsMatrixLtPred τ Δ) : Siegel (τ + t • Δ) := by
  have hs : (τ + t • Δ).IsSymm := hτ.add (hΔ.smul t)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · change ((τ + t • Δ).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.eq]
  · rw [star_trivial, matrix_linear_eq_of_matrix_lem_476]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn]
    have hpos := ht _ hy
    have e : zmodZmodDef_22 τ Δ t x = ‖x‖ ^ 2 * zmodZmodDef_22 τ Δ t (‖x‖⁻¹ • x) := by
      rw [matrix_linear_eq_of_matrix_lem_1350, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [e]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hpos

private theorem matrix_linear_prop_of_matrix_lem_204 (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    IsOpen (IsMatrixAbsMatrixLtPred τ Δ) := by
  have hq : ∀ A : Matrix (Fin g) (Fin g) ℝ,
      Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A *ᵥ p.2) := fun A =>
    continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hc : Continuous fun p : ℂ × (Fin g → ℝ) => zmodZmodDef_22 τ Δ p.1 p.2 :=
    ((hq _).add ((Complex.continuous_re.comp continuous_fst).mul (hq _))).add
      ((Complex.continuous_im.comp continuous_fst).mul (hq _))
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun s x => 0 < zmodZmodDef_22 τ Δ s x) fun x hx =>
      (isOpen_lt continuous_const hc).mem_nhds (ht x hx)

private theorem convex_prop_of_matrix_lem (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ (IsMatrixAbsMatrixLtPred τ Δ) := by
  intro s hs t ht a b ha hb hab x hx
  have e : zmodZmodDef_22 τ Δ (a • s + b • t) x = a * zmodZmodDef_22 τ Δ s x + b * zmodZmodDef_22 τ Δ t x := by
    simp only [zmodZmodDef_22, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (-(x ⬝ᵥ (τ.map Complex.im *ᵥ x))) * hab
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht x hx
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs x hx)) (mul_nonneg hb (ht x hx).le)

private theorem diff_on_diff_eq_of_mvpoly_poly_lem_2 (hθ : IsDiffOnDiffMatrixEqPred) {M : ℕ}
    (a b : ℂ) (τ Δ : Matrix (Fin g) (Fin g) ℂ) (hΔ : Δ.IsSymm)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :
    DifferentiableOn ℂ (fun t : ℂ => eval ((a + t * b) • matrixDef_668 M (τ + t • Δ)) P)
      {t | Siegel (τ + t • Δ)} := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p c hp =>
    simp only [eval_mul, eval_X, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (((differentiableOn_const a).add (differentiableOn_id.mul
      (differentiableOn_const b))).mul (hθ g M c τ Δ hΔ))

theorem mvpoly_poly_mem_lem_270 : IsSchemesCurvesEqPred54 := by
  intro hθ g M
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) ∈ mvpolyPolyIdealDef_90 g M := htop ▸ Submodule.mem_top
    have := (matrix_iff_of_mvpoly_poly_lem_2 1).1 h1 1 _ (matrix_eq_lem_2674 g)
    simp at this
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨hP, hQ⟩ := not_or.1 coeff_ne_zero_of_val_lem
    simp only [matrix_iff_of_mvpoly_poly_lem_2, not_forall] at hP hQ
    obtain ⟨s₁, τ₁, hτ₁, hP₁⟩ := hP
    obtain ⟨s₂, τ₂, hτ₂, hQ₂⟩ := hQ
    have hΔ : (τ₂ - τ₁).IsSymm := hτ₂.1.sub hτ₁.1
    have hUS : IsMatrixAbsMatrixLtPred τ₁ (τ₂ - τ₁) ⊆ {t | Siegel (τ₁ + t • (τ₂ - τ₁))} :=
      fun t ht => matrix_linear_prop_of_matrix_lem_228 hτ₁.1 hΔ ht
    have h0 : (0 : ℂ) ∈ IsMatrixAbsMatrixLtPred τ₁ (τ₂ - τ₁) := matrix_linear_mem_of_matrix_lem_72 (by simpa using hτ₁)
    have h1 : (1 : ℂ) ∈ IsMatrixAbsMatrixLtPred τ₁ (τ₂ - τ₁) := matrix_linear_mem_of_matrix_lem_72 (by simpa using hτ₂)
    have hUo := matrix_linear_prop_of_matrix_lem_204 τ₁ (τ₂ - τ₁)
    have hf := (diff_on_diff_eq_of_mvpoly_poly_lem_2 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ P).mono hUS
    have hh := (diff_on_diff_eq_of_mvpoly_poly_lem_2 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ Q).mono hUS
    have core_arithmetic_eq_zero_lem_46 : eval ((s₁ + (0 : ℂ) * (s₂ - s₁)) • matrixDef_668 M (τ₁ + (0 : ℂ) • (τ₂ - τ₁))) P
        ≠ 0 := by simpa using hP₁
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun t : ℂ => eval ((s₁ + t * (s₂ - s₁)) •
        matrixDef_668 M (τ₁ + t • (τ₂ - τ₁))) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hf.continuousOn.continuousAt (hUo.mem_nhds h0)).eventually_ne core_arithmetic_eq_zero_lem_46,
        hUo.mem_nhds h0] with t hft htU
      have hz := (matrix_iff_of_mvpoly_poly_lem_2 (P * Q)).1 hPQ (s₁ + t * (s₂ - s₁)) _ (hUS htU)
      rw [eval_mul] at hz
      exact (mul_eq_zero.1 hz).resolve_left hft
    have witt_subspace_eq_zero_lem_174 := (hh.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_prop_of_matrix_lem τ₁ (τ₂ - τ₁)).isPreconnected h0 matrix_linear_eq_of_mvpoly_poly_lem_12 h1
    exact hQ₂ (by simpa using witt_subspace_eq_zero_lem_174)

end Arithmetic2.AbelianHeights
