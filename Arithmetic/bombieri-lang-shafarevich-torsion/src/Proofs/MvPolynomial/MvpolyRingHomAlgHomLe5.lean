module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_le_lem_7248 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem mvpoly_aeval_eq_of_ring_hom_lem {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem mvpoly_norm_le_of_complex_lem_9 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (mvpolyCoeffSumDef_18 P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, mvpolyCoeffSumDef_18, Nat.cast_sum, Finset.sum_mul]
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

namespace AuxNs211
variable {X a b s : ℕ} {y y' : auxDef_9537 s}

theorem mono (h : AuxNs211 X a y) (hX : 2 ≤ X) (hab : a ≤ b) : AuxNs211 X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [aux_le_lem_7248 hX hr]) hab)

theorem aux_sym_191 (h : AuxNs211 X b y) : AuxNs211 X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : AuxNs211 X a y) (h' : AuxNs211 X b y') (hX : 2 ≤ X) : AuxNs211 X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := aux_le_lem_7248 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have aux_sym_7858 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : AuxNs211 X a y) (h' : AuxNs211 X b y') : AuxNs211 X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem aux_lem_30643 (hX : 2 ≤ X) {P : mvpolyDef_89 s} (hP : aux_sym_270 X b P) : AuxNs211 X b (ringHomDef P) := by
  intro χ r hr ht
  rw [show χ (ringHomDef P) = _ from mvpoly_aeval_eq_of_ring_hom_lem (χ.comp ringHomDef) P]
  refine (mvpoly_norm_le_of_complex_lem_9 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem mvpoly_aeval_lem_36 (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → auxDef_9537 s} (hP : aux_sym_270 X a P)
    (aux_sym_6589 : ∀ i, AuxNs211 X b (v i)) : AuxNs211 X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [aux_le_lem_7248 hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using mvpoly_aeval_eq_of_ring_hom_lem (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (mvpoly_norm_le_of_complex_lem_9 P _ hR (fun i => aux_sym_6589 i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have h_step_5195 : (mvpolyCoeffSumDef_18 P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (mvpolyCoeffSumDef_18 P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right h_step_5195 (pow_nonneg (by linarith) _)

theorem of_alg_hom_lem_5 (h : AuxNs211 X b y) (φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s) (hφ : IsIntegral (mvpolyDef_89 s) (φ y)) :
    AuxNs211 X b (⟨φ y, hφ⟩ : auxDef_9537 s) := by
  intro χ r hr ht
  let f : auxDef_9537 s →ₐ[mvpolyDef_89 s] auxDef_5737 s :=
    ((φ : auxDef_5737 s →ₐ[localizationDef_13 s] auxDef_5737 s).restrictScalars (mvpolyDef_89 s)).comp
      (integralClosure (mvpolyDef_89 s) (auxDef_5737 s)).val
  let ψ : auxDef_9537 s →ₐ[mvpolyDef_89 s] auxDef_9537 s := f.codRestrict (integralClosure (mvpolyDef_89 s) (auxDef_5737 s)) fun w =>
    IsIntegral.map ((φ : auxDef_5737 s →ₐ[localizationDef_13 s] auxDef_5737 s).restrictScalars (mvpolyDef_89 s)) w.2
  have hψ : ∀ p, ψ (ringHomDef p) = ringHomDef p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : auxDef_9537 s →+* auxDef_9537 s)) r hr fun i => by
    show ‖χ (ψ (ringHomDef (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end AuxNs211

theorem aux_lem_7820 : auxDef_4380 := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.aux_sym_191, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => AuxNs211.aux_lem_30643 hX hP, fun ι P v hP aux_sym_6589 => AuxNs211.mvpoly_aeval_lem_36 hX hP aux_sym_6589,
    fun φ hφ h => h.of_alg_hom_lem_5 φ hφ⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
