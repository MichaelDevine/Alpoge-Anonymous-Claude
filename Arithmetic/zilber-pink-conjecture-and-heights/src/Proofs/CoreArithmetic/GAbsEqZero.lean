import Proofs.MatrixLinear.GMatrixLinearEqPart2
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Complex Filter Topology Metric
open PureShimura.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem abs_eq_zero_lem_116 (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem abs_eq_zero_lem_106 (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def idealSumDef (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem core_arithmetic_eq_lem_14018 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : idealSumDef s a * a = s • idealSumDef s a ∧ a * idealSumDef s a = s • idealSumDef s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [idealSumDef, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem core_arithmetic_eq_lem_6962 {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : idealSumDef s a * W = W := by
  simp only [idealSumDef, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem schemes_curves_ne_zero_lem_44 {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem core_arithmetic_eq_zero_lem_572 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * idealSumDef s a = 0 ∧ idealSumDef (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨abs_eq_zero_lem_116 h ?_ (schemes_curves_ne_zero_lem_44 hs), abs_eq_zero_lem_106 h ?_ (schemes_curves_ne_zero_lem_44 hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (core_arithmetic_eq_lem_14018 h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (core_arithmetic_eq_lem_14018 h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem core_arithmetic_eq_lem_2594 (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : idealSumDef I a * (U * Z - Z * U) = idealSumDef I a * (U * Z - Z * U) * idealSumDef I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_zero_lem_572 h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - idealSumDef I a) = -I • idealSumDef (-I) a := by
    rw [mul_sub, mul_one, (core_arithmetic_eq_lem_14018 h I_sq).2, idealSumDef, idealSumDef]
    linear_combination (norm := module) I_sq • a
  have h4 := core_arithmetic_eq_lem_6962 (W := U * (1 - idealSumDef I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : idealSumDef I a * Z * idealSumDef (-I) a = 0 := by
    simp only [idealSumDef, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (idealSumDef I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem core_arithmetic_eq_zero_lem_448 {x : Fin n → ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (idealSumDef I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z = 0 := by
  have h1 := matrix_eq_lem_1636 (L := L) u T z
  rw [matrix_eq_lem_1910 u T, e, matrix_linear_eq_lem_12614 T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * matrix_linear_mem_lem_2370 L ℂ = -(matrix_linear_mem_lem_2370 L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, matrix_linear_eq_lem_290, mul_neg]
    simp only [← mul_assoc, matrix_linear_eq_lem_290, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (matrix_linear_mem_lem_2370 L ℂ).det := (det_ne_zero_lem_14 hx).isUnit
  have h3 := congrArg (fun M => (M * (matrix_linear_mem_lem_2370 L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [idealSumDef, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ z) * I_sq
variable (L κ) in
def ConvexMeasureNs736 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • matrixDef_424 κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [matrix_linear_eq_lem_7480, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [matrix_linear_eq_zero_lem_1314, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [matrix_linear_eq_lem_7480, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [matrix_linear_eq_zero_lem_1314, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem matrix_sum_eq_lem_132 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem core_arithmetic_eq_lem_13012 {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (ConvexMeasureNs736 L κ ℤ u z).map f = ConvexMeasureNs736 L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← matrix_sum_eq_lem_132]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ matrix_linear_mem_lem_2370 L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, matrix_linear_mem_lem_2370]
  rw [ConvexMeasureNs736, ConvexMeasureNs736, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_8]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem core_arithmetic_eq_of_matrix_lem_450 {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : MatrixLinearNs2814 L g) (e : g * g' = 1) (u z : Fin n → R) :
    rho κ g * ConvexMeasureNs736 L κ R u z = ConvexMeasureNs736 L κ R (g *ᵥ u) (g *ᵥ z) * rho κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ g *ᵥ z = u ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.matrix_linear_mem_lem_2370 e]
  simp only [ConvexMeasureNs736, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.matrix_linear_le_of_matrix_lem_2,
    matrix_lt_lem_54 (h _)]
theorem core_arithmetic_eq_zero_of_matrix_lem_16 {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * ConvexMeasureNs736 L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * ConvexMeasureNs736 L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem core_arithmetic_eq_zero_lem_140 (D : PolynomialRingsNs280) {Z : IsPolynomialRingsEqPred490 D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [PolynomialRingsNs280.e2, matrix_linear_eq_lem_11984, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem core_arithmetic_eq_lem_14982 (u v : Fin n → ℝ) : mvpoly_poly_eq_lem_10 (u + v) = mvpoly_poly_eq_lem_10 u + mvpoly_poly_eq_lem_10 v := funext fun _ => ofReal_add _ _
theorem matrix_eq_lem_2468 (u v : Fin n → ℝ) : ad L ℂ (mvpoly_poly_eq_lem_10 u) *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 (ad L ℝ u *ᵥ v) := by rw [matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
theorem core_arithmetic_eq_of_matrix_lem_304 {g : Matrix (Fin n) (Fin n) ℝ} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (mvpoly_poly_eq_lem_10 v) = ad L ℂ (g.map ofRealHom *ᵥ mvpoly_poly_eq_lem_10 v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ mvpoly_poly_eq_lem_10 v = _ from (matrix_linear_eq_of_matrix_lem_1158 g v).symm, matrix_eq_lem_400, matrix_eq_lem_400]
    exact this
  rw [show x = mvpoly_poly_eq_lem_10 (fun i => (x i).re) + I • mvpoly_poly_eq_lem_10 fun i => (x i).im from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]]
  simp only [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem core_arithmetic_eq_zero_lem_48 (aut : N.IsArtinGaloisExistsPred448) (D : PolynomialRingsNs280) {x h : IsPolynomialRingsEqPred490 D.n ℝ} (t : CoreArithmeticNs1322 D.L x h) : ∃ η : IsPolynomialRingsEqPred490 D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.mvpoly_poly_coeff_ne_zero_lem x = D.mvpoly_poly_coeff_ne_zero_lem x ∧ η = mvpoly_poly_eq_lem_10 h + I • mvpoly_poly_eq_lem_10 (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ ConvexMeasureNs1494 D.L h 1, ad D.L ℂ (D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x) *ᵥ mvpoly_poly_eq_lem_10 u = -I • mvpoly_poly_eq_lem_10 u := by
  obtain ⟨η, hη⟩ : ∃ η, η = mvpoly_poly_eq_lem_10 h + I • mvpoly_poly_eq_lem_10 (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, mvpoly_poly_eq_lem_10 (-v) = -mvpoly_poly_eq_lem_10 v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, matrix_eq_lem_2468, matrix_eq_lem_2468, t.cont_measurable_norm_eq_lem, matrix_eq_lem_1910 x h, cn]
    linear_combination (norm := module) (-I_sq) • mvpoly_poly_eq_lem_10 (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ matrix_linear_nonempty_lem_12 D.L := ⟨by rw [matrix_linear_eq_lem_11984, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [matrix_linear_eq_lem_11984, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, cn, matrix_linear_eq_lem_11984, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (core_arithmetic_eq_zero_lem_572 (matrix_linear_eq_lem_2648 t.mem) I_sq (U := ad D.L ℂ η) (by rw [← matrix_linear_eq_lem_4996, h1, matrix_linear_eq_zero_lem_1314])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * idealSumDef I _ = idealSumDef I _
    simp only [PolynomialRingsNs280.e2, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_11984, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (x + ad D.L ℝ h *ᵥ x) - I • mvpoly_poly_eq_lem_10 h := by
    rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_eq_lem_1910 η, h1, mulVec_neg,
      mulVec_smul, matrix_linear_eq_zero_lem_986, core_arithmetic_eq_lem_14982, hη]
    linear_combination (norm := module) (-I_sq) • mvpoly_poly_eq_lem_10 (ad D.L ℝ h *ᵥ x)
  have e := core_arithmetic_eq_zero_lem_140 D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x) := by
    rw [MatrixLinearNs2814.matrix_linear_eq_lem_11628 ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← matrix_linear_eq_lem_2648 t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.core_arithmetic_le_lem_14
  have core_arithmetic_eq_lem_23628 : ∀ u ∈ ConvexMeasureNs1494 D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ ConvexMeasureNs1494 D.L h 1 ∧
      ad D.L ℂ (mvpoly_poly_eq_lem_10 (x + ad D.L ℝ h *ᵥ x) - I • mvpoly_poly_eq_lem_10 h) *ᵥ mvpoly_poly_eq_lem_10 u = mvpoly_poly_eq_lem_10 (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • mvpoly_poly_eq_lem_10 u :=
    fun u hu => ⟨by
      rw [coeff_iff_lem_68, matrix_linear_eq_lem_128, coeff_iff_lem_68.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, coeff_iff_lem_68.1 hp,
        coeff_iff_lem_68.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, matrix_linear_eq_zero_lem_1314, smul_mulVec,
        t.matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_ne_zero_lem_444 hp hu) (by norm_num), smul_zero], by
      rw [matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, sub_mulVec, smul_mulVec, matrix_eq_lem_2468, matrix_eq_lem_2468, coeff_iff_lem_68.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ mvpoly_poly_eq_lem_10 u) h5
  obtain ⟨a1, mvpoly_poly_eq_lem_1986⟩ := core_arithmetic_eq_lem_23628 u hu
  obtain ⟨a2, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_lem_23628 _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, (core_arithmetic_eq_lem_23628 _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have h_dvd_hyp_98 : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [mvpoly_poly_eq_lem_10, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have h_eq_hyp_32 : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [h_dvd_hyp_98, mulVec_zero, Pi.zero_apply, mvpoly_poly_eq_lem_10, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [mvpoly_poly_eq_lem_1986, h_eq_hyp_32, show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end PureShimura.CombinatoricsGraphNs1064.G
