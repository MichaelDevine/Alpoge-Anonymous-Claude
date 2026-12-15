module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem polynomial_rings_le_lem_1330 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem mvpoly_poly_eq_lem_418 {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem mvpoly_poly_norm_le_lem_20 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (mvpolyPolySuppDef_48 P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, mvpolyPolySuppDef_48, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace PolynomialRingsNs56
variable {X a b s : ℕ} {y y' : artinGaloisDef_1112 s}

theorem mono (h : PolynomialRingsNs56 X a y) (hX : 2 ≤ X) (hab : a ≤ b) : PolynomialRingsNs56 X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [polynomial_rings_le_lem_1330 hX hr]) hab)

theorem mvpoly_poly_eq_lem_14 (h : PolynomialRingsNs56 X b y) : PolynomialRingsNs56 X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') (hX : 2 ≤ X) : PolynomialRingsNs56 X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := polynomial_rings_le_lem_1330 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : PolynomialRingsNs56 X a y) (h' : PolynomialRingsNs56 X b y') : PolynomialRingsNs56 X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem mvpoly_poly_le_lem_326 (hX : 2 ≤ X) {P : mvpolyPolyDef_380 s} (hP : ConvexMeasurePermNs X b P) : PolynomialRingsNs56 X b (artinGaloisDef_46 P) := by
  intro χ r hr ht
  rw [show χ (artinGaloisDef_46 P) = _ from mvpoly_poly_eq_lem_418 (χ.comp artinGaloisDef_46) P]
  refine (mvpoly_poly_norm_le_lem_20 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem mvpoly_poly_prop_lem_188 (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → artinGaloisDef_1112 s} (hP : ConvexMeasurePermNs X a P)
    (core_arithmetic_eq_lem_15176 : ∀ i, PolynomialRingsNs56 X b (v i)) : PolynomialRingsNs56 X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [polynomial_rings_le_lem_1330 hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using mvpoly_poly_eq_lem_418 (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (mvpoly_poly_norm_le_lem_20 P _ hR (fun i => core_arithmetic_eq_lem_15176 i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have h_step_hyp_5936 : (mvpolyPolySuppDef_48 P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (mvpolyPolySuppDef_48 P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right h_step_hyp_5936 (pow_nonneg (by linarith) _)

theorem polynomial_rings_prop_lem_14 (h : PolynomialRingsNs56 X b y) (φ : artinGaloisDef_666 s ≃ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s) (hφ : IsIntegral (mvpolyPolyDef_380 s) (φ y)) :
    PolynomialRingsNs56 X b (⟨φ y, hφ⟩ : artinGaloisDef_1112 s) := by
  intro χ r hr ht
  let f : artinGaloisDef_1112 s →ₐ[mvpolyPolyDef_380 s] artinGaloisDef_666 s :=
    ((φ : artinGaloisDef_666 s →ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s).restrictScalars (mvpolyPolyDef_380 s)).comp
      (integralClosure (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)).val
  let ψ : artinGaloisDef_1112 s →ₐ[mvpolyPolyDef_380 s] artinGaloisDef_1112 s := f.codRestrict (integralClosure (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)) fun w =>
    IsIntegral.map ((φ : artinGaloisDef_666 s →ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s).restrictScalars (mvpolyPolyDef_380 s)) w.2
  have hψ : ∀ p, ψ (artinGaloisDef_46 p) = artinGaloisDef_46 p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : artinGaloisDef_1112 s →+* artinGaloisDef_1112 s)) r hr fun i => by
    show ‖χ (ψ (artinGaloisDef_46 (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end PolynomialRingsNs56

theorem combinatorics_graph_eq_lem_1352 : IsMvpolyPolyLePred26 := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.mvpoly_poly_eq_lem_14, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => PolynomialRingsNs56.mvpoly_poly_le_lem_326 hX hP, fun ι P v hP core_arithmetic_eq_lem_15176 => PolynomialRingsNs56.mvpoly_poly_prop_lem_188 hX hP core_arithmetic_eq_lem_15176,
    fun φ hφ h => h.polynomial_rings_prop_lem_14 φ hφ⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
