import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma diff_on_diff_det_eq_lem {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma diff_on_diff_eq_lem_12 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((diff_on_diff_det_eq_lem h).inv hd).mul (diff_on_diff_det_eq_lem fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma det_ne_zero_lem_42 (val_fld_2546 : PolynomialRingsNs2206) {τ₀ τ : ArtinGaloisNs1088 g} (h₀ : τ₀ ∈ absDef_314 g) (h : τ ∈ absDef_314 g) :
    (τ - IsPolynomialRingsExistsPred102 τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := val_fld_2546 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + co τ₀ τ = (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def sumAbsDef {m : ℕ} (b : Fin m → ArtinGaloisNs1088 g) (c : Fin m → ℂ) : ArtinGaloisNs1088 g := ∑ k, c k • b k

private def matrixLinearDef_872 (τ₀ : ArtinGaloisNs1088 g) (W : PlacedSiteTensor g ℂ) (s : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g :=
  matrixDef_792 τ₀ * (1 - IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀

private lemma matrix_linear_eq_lem_7952 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) :
    (matrix_linear_exists_lem_20 v Y).map f = matrix_linear_exists_lem_20 (v.map f) (Y.map f) := by
  ext i j
  simp [matrix_linear_exists_lem_20, map_sum, map_mul]

private lemma mvpoly_poly_eq_lem_1700 {m : ℕ} (τ₀ : ArtinGaloisNs1088 g) (b : Fin m → ArtinGaloisNs1088 g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ⊕ Fin m) ℂ,
      ∀ (W : PlacedSiteTensor g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = matrixLinearDef_872 τ₀ W (sumAbsDef b c) p.1 p.2 := by
  classical
  let CoreArithmeticNs782 : ℂ →+* MvPolynomial (((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ⊕ Fin m) ℂ := C
  let artinGaloisDef_1286 := ∑ k, (X (Sum.inr k) : MvPolynomial (((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ⊕ Fin m) ℂ) • (b k).map CoreArithmeticNs782
  let mvpolyPolyMatrixDef_156 := (matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀)).map CoreArithmeticNs782 * artinGaloisDef_1286 * (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀)).map CoreArithmeticNs782
  let WP : PlacedSiteTensor g (MvPolynomial (((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let IsCombinatoricsGraphLePred42 := (matrixDef_792 τ₀).map CoreArithmeticNs782 * (1 - mvpolyPolyMatrixDef_156) * matrix_linear_exists_lem_20 WP ((core_arithmetic_le_lem_90 τ₀).map CoreArithmeticNs782 + CoreArithmeticNs782 2 • mvpolyPolyMatrixDef_156) * (1 + mvpolyPolyMatrixDef_156) * (matrixDef_106 τ₀).map CoreArithmeticNs782
  refine ⟨fun p => IsCombinatoricsGraphLePred42 p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map CoreArithmeticNs782).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [CoreArithmeticNs782]
  have hs : artinGaloisDef_1286.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = sumAbsDef b c := by
    ext i j
    simp [artinGaloisDef_1286, sumAbsDef, CoreArithmeticNs782, Matrix.sum_apply]
  have hxi : mvpolyPolyMatrixDef_156.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = IsMvpolyPolyMvpolyLePred2 τ₀ (sumAbsDef b c) := by
    simp only [mvpolyPolyMatrixDef_156, Matrix.map_mul, hC, hs, IsMvpolyPolyMvpolyLePred2]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : IsCombinatoricsGraphLePred42.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = matrixLinearDef_872 τ₀ W (sumAbsDef b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (mvpolyPolyMatrixDef_156 i j) = IsMvpolyPolyMvpolyLePred2 τ₀ (sumAbsDef b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - mvpolyPolyMatrixDef_156).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - IsMvpolyPolyMvpolyLePred2 τ₀ (sumAbsDef b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + mvpolyPolyMatrixDef_156).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + IsMvpolyPolyMvpolyLePred2 τ₀ (sumAbsDef b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((core_arithmetic_le_lem_90 τ₀).map CoreArithmeticNs782 + CoreArithmeticNs782 2 • mvpolyPolyMatrixDef_156).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ (sumAbsDef b c) := by
      ext i j; simp [CoreArithmeticNs782, hx]
    simp only [IsCombinatoricsGraphLePred42, matrixLinearDef_872, Matrix.map_mul, hC, matrix_linear_eq_lem_7952, hW, h1, h2, h3]
  show eval _ (IsCombinatoricsGraphLePred42 p.1 p.2) = _
  rw [← key]; rfl

private lemma matrix_linear_eq_lem_7524 (W : PlacedSiteTensor g ℂ) (Y Z : AbelianHeightsNs14 g ℂ) : matrix_linear_exists_lem_20 W (Y + Z) = matrix_linear_exists_lem_20 W Y + matrix_linear_exists_lem_20 W Z := by
  ext i j
  simp [matrix_linear_exists_lem_20, mul_add, Finset.sum_add_distrib]

private lemma matrix_linear_eq_lem_3224 (W : PlacedSiteTensor g ℂ) (e : ℂ) (Y : AbelianHeightsNs14 g ℂ) : matrix_linear_exists_lem_20 W (e • Y) = e • matrix_linear_exists_lem_20 W Y := by
  ext i j
  simp [matrix_linear_exists_lem_20, Finset.mul_sum, mul_left_comm]

private lemma matrix_eq_lem_528 (τ₀ s : ArtinGaloisNs1088 g) (e : ℂ) : IsMvpolyPolyMvpolyLePred2 τ₀ (e • s) = e • IsMvpolyPolyMvpolyLePred2 τ₀ s := by
  simp [IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]

private lemma matrix_linear_eq_lem_1016 (τ₀ : ArtinGaloisNs1088 g) (W : PlacedSiteTensor g ℂ) (s : ArtinGaloisNs1088 g) (e : ℂ) :
    matrixLinearDef_872 τ₀ W (e • s) = matrixDef_792 τ₀ * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * matrixDef_106 τ₀ +
      e • (matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) + matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀)) *
        matrixDef_106 τ₀) +
      e ^ 2 • (matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s)) -
        IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀) +
      e ^ 3 • (matrixDef_792 τ₀ * (-(IsMvpolyPolyMvpolyLePred2 τ₀ s * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s)) * IsMvpolyPolyMvpolyLePred2 τ₀ s)) * matrixDef_106 τ₀) := by
  simp only [matrixLinearDef_872, matrix_eq_lem_528, matrix_linear_eq_lem_7524, matrix_linear_eq_lem_3224]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma has_deriv_eq_lem (τ₀ : ArtinGaloisNs1088 g) (W : PlacedSiteTensor g ℂ) (s : ArtinGaloisNs1088 g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => matrixLinearDef_872 τ₀ W (e • s) i j)
      ((matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) + matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀)) *
        matrixDef_106 τ₀) i j) 0 := by
  simp_rw [matrix_linear_eq_lem_1016]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) + matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀)) *
    matrixDef_106 τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((matrixDef_792 τ₀ * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * matrixDef_106 τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s)) -
        IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((matrixDef_792 τ₀ * (-(IsMvpolyPolyMvpolyLePred2 τ₀ s * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s)) * IsMvpolyPolyMvpolyLePred2 τ₀ s)) * matrixDef_106 τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma mvpoly_poly_sum_eq_lem_12 {m : ℕ} (A₀ : ArtinGaloisNs1088 g) (b : Fin m → ArtinGaloisNs1088 g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + sumAbsDef b c := by
  ext i j
  simp [sumAbsDef, Matrix.sum_apply, map_sum]

private lemma det_ne_zero_of_mvpoly_poly_lem_4 {m : ℕ} (A₀ B : ArtinGaloisNs1088 g) (b : Fin m → ArtinGaloisNs1088 g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + sumAbsDef b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + sumAbsDef b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 : AP.map (eval c) = A₀ + sumAbsDef b c := mvpoly_poly_sum_eq_lem_12 A₀ b c
  have diff_det_eq_of_matrix_lem_6 : eval c AP.det = (A₀ + sumAbsDef b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, mvpoly_poly_coeff_eq_lem_106]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + sumAbsDef b c).adjugate p.1 p.2 := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, diff_det_eq_of_matrix_lem_6] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, diff_det_eq_of_matrix_lem_6, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end MatrixLinearNs2372

open Matrix Complex MvPolynomial MatrixLinearNs2372 in
theorem MatrixLinearNs2372.PolynomialRingsNs642.IsComplexAnalyticEqPred260 : MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MvpolyPolyFinrankStruct26 → MatrixLinearNs2372.MvpolyPolyStruct106 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred34 → MatrixLinearNs2372.PolynomialRingsNs120 := by
  intro val_fld_2546 val_fld_3896 val_fld_4714 h_step_hyp_55404 h_step_hyp_41748 h_step_hyp_4462 g 𝔥 𝔩 N v τ w hτ hw hrk hw0 core_arithmetic_eq_lem_15176 hadm h_step_hyp_32212 h_step_hyp_44144
  classical
  set τ₀ := τ 0 with h_step_hyp_15398
  have h₀ : τ₀ ∈ absDef_314 g := hadm.1
  obtain ⟨matrix_linear_eq_lem_10524, h_step_hyp_2388, h_step_hyp_28598, -⟩ := val_fld_2546 g τ₀ h₀
  obtain ⟨h_eq_hyp_9392, h_witt_le_hyp, h_step_hyp_27034⟩ := h_step_hyp_4462 g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((val_fld_3896 g τ₀ h₀).2.2.2 𝔩 h_step_hyp_32212).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → ArtinGaloisNs1088 g := fun k => (b k : ArtinGaloisNs1088 g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ absDef_314 g := fun t ht => (h_step_hyp_44144 t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (val_fld_4714 g 𝔩 τ₀ h_step_hyp_32212 (τ t) (hsg t ht)).1 (h_step_hyp_44144 t ht).1
  have h_mem_hyp_2054 : ∀ x ∈ slice 𝔩 τ₀, sumAbsDef bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, sumAbsDef bv (c t) = co τ₀ (τ t) :=
    fun t ht => h_mem_hyp_2054 _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← h_step_hyp_15398, h_step_hyp_28598]
  have hc : ComplexAnalyticNs154 c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine diff_on_diff_eq_lem_12 (A := fun t => τ t - IsPolynomialRingsExistsPred102 τ₀) (fun a b' => ?_)
      (fun t ht => det_ne_zero_lem_42 val_fld_2546 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := mvpoly_poly_eq_lem_1700 τ₀ bv
  have h_step_hyp_35400 : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (artinGaloisDef_934 w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := matrix_linear_eq_lem_10524 (τ t) (hsg t ht)
    have hk : WittSubspacePointsNs4 (w t) (matrixLinearDef_1386 τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (h_step_hyp_44144 t ht).2
    have h0 := h_witt_le_hyp _ hd.1 (w t) hk
    rw [show artinGaloisDef_934 w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [matrixLinearDef_872, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = sumAbsDef bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have diff_deriv_eq_lem_12 : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (artinGaloisDef_934 w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := sumAbsDef bv y with hs
    have polynomial_rings_eq_lem_5442 : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : PlacedSiteTensor g ℂ := v.map (Int.cast : ℤ → ℂ)
    have h_eq_hyp_9734 : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (artinGaloisDef_934 w 0) (c 0 + e • y)) (E p)) =
        fun e => matrixLinearDef_872 τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show artinGaloisDef_934 w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [sumAbsDef, hs, Finset.smul_sum, smul_smul]
    have hD : matrixDef_792 τ₀ * ((2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) + matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀)) *
        matrixDef_106 τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [h_eq_hyp_9734, (has_deriv_eq_lem τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (h_step_hyp_27034 𝔥 N v hadm core_arithmetic_eq_lem_15176).1
    have hinner : (2 : ℂ) • matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) + matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * matrix_linear_exists_lem_20 W (core_arithmetic_le_lem_90 τ₀) =
        (2 : ℂ) • (matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (h_eq_hyp_9392 s).1, (h_eq_hyp_9392 s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : matrixDef_792 τ₀ * (matrix_linear_exists_lem_20 W (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (h_step_hyp_27034 𝔥 N v hadm core_arithmetic_eq_lem_15176).2 s (hsym s polynomial_rings_eq_lem_5442) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have h_step_hyp_28662 : IsMvpolyPolyMatrixExistsPred142 (1 + Module.finrank ℂ U) c := h_step_hyp_55404 _ (Fin g × Fin g) m 1 (artinGaloisDef_934 w) c E U hw hc hrk h_step_hyp_35400 diff_deriv_eq_lem_12
  rw [← hU]
  refine (h_step_hyp_41748 (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (artinGaloisDef_934 τ) hc hτ h_step_hyp_28662).2 fun p => ?_
  obtain ⟨P, hP⟩ := det_ne_zero_of_mvpoly_poly_lem_4 ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹) (IsPolynomialRingsExistsPred102 τ₀) bv p
  have h_step_hyp_58940 : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + sumAbsDef bv (c t)).det ≠ 0 ∧
      artinGaloisDef_934 τ t p = (IsPolynomialRingsExistsPred102 τ₀ + ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + sumAbsDef bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := matrix_linear_eq_lem_10524 (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(h_step_hyp_2388 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show artinGaloisDef_934 τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (h_step_hyp_58940 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(h_step_hyp_58940 t ht).2]
  exact (hP _ (h_step_hyp_58940 t ht).1).2
