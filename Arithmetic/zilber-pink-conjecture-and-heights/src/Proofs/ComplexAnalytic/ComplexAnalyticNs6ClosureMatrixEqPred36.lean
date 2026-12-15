import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def IsMatrixEqPred36 {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, IsMatrixLinearEqPred582 D fun w => M w i j

private theorem complex_analytic_eq_lem_822 (h0 : MatrixLinearNs996) {φ ψ : (d → ℂ) → ℂ} (hφ : IsMatrixLinearEqPred582 D φ) (hψ : IsMatrixLinearEqPred582 D ψ) :
    IsMatrixLinearEqPred582 D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem complex_analytic_eq_lem_1020 (h0 : MatrixLinearNs996) {φ ψ : (d → ℂ) → ℂ} (hφ : IsMatrixLinearEqPred582 D φ) (hψ : IsMatrixLinearEqPred582 D ψ) :
    IsMatrixLinearEqPred582 D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem mvpoly_poly_eq_lem_2570 (h0 : MatrixLinearNs996) (z : ℂ) : IsMatrixLinearEqPred582 D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem sum_mem_lem_620 (h0 : MatrixLinearNs996) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, IsMatrixLinearEqPred582 D (f k)) : IsMatrixLinearEqPred582 D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_2570 h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact complex_analytic_eq_lem_822 h0 (hf k) ih

private theorem mvpoly_poly_eq_of_matrix_lem_14 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem complex_analytic_eq_of_matrix_lem_40 (h0 : MatrixLinearNs996) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : IsMatrixEqPred36 D A) (hB : IsMatrixEqPred36 D B) :
    IsMatrixEqPred36 D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum_mem_lem_620 h0 _ fun k => complex_analytic_eq_lem_1020 h0 (hA i k) (hB k j)

private theorem complex_analytic_eq_of_matrix_lem_6 (h0 : MatrixLinearNs996) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : IsMatrixEqPred36 D A) (hB : IsMatrixEqPred36 D B) : IsMatrixEqPred36 D fun w => A w - B w := by
  intro i j
  have h := complex_analytic_eq_lem_822 h0 (hA i j) (complex_analytic_eq_lem_1020 h0 (mvpoly_poly_eq_lem_2570 h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem sum_eq_of_matrix_lem_130 (h0 : MatrixLinearNs996) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, IsMatrixLinearEqPred582 D (φ k)) (hB : ∀ k, IsMatrixEqPred36 D (B k)) :
    IsMatrixEqPred36 D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_mem_lem_620 h0 _ fun k => complex_analytic_eq_lem_1020 h0 (hφ k) (hB k i j)

private theorem complex_analytic_eq_of_matrix_det_lem_4 (h0 : MatrixLinearNs996) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : IsMatrixEqPred36 D A) (diff_det_eq_of_matrix_lem_6 : ∀ w ∈ D, (A w).det ≠ 0) :
    IsMatrixEqPred36 D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, IsMatrixLinearEqPred582 D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : IsMatrixLinearEqPred582 D fun w => (A w).det := by
    simp only [fun w => (mvpoly_poly_eq_of_matrix_lem_14 (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : IsMatrixLinearEqPred582 D fun w => (A w).adjugate i j := by
    simp only [fun w => (mvpoly_poly_eq_of_matrix_lem_14 (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd diff_det_eq_of_matrix_lem_6
  have h := complex_analytic_eq_lem_1020 h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section ComplexAnalyticNs64
variable {g : CoreArithmeticNs1034} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : MatrixLinearNs1134 g m} {v1 : complexAnalyticDef_90 g}
  {C : ComplexAnalyticNs122 U v1} {α : ℂ → complexAnalyticDef_90 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem det_ne_zero_lem_84 :
    IsAnalyticMatrixMatrixEqPred ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have h := ((C.analytic_fld_6 v core_arithmetic_eq_lem_15176).inv (C.ne v core_arithmetic_eq_lem_15176).1).mul (C.val_fld_4678 i j v (C.sub core_arithmetic_eq_lem_15176))
    exact h
  · simp [ComplexAnalyticNs122.G, (C.ne v core_arithmetic_eq_lem_15176).1, (C.ne v core_arithmetic_eq_lem_15176).2]

private theorem det_ne_zero_lem_132 (X : ComplexAnalyticNs64 C α ρ a) :
    IsAnalyticMatrixMatrixEqPred ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => det_ne_zero_lem_84.2 _ (X.matrix_linear_eventually_lem_18 w hw).1⟩
  exact (det_ne_zero_lem_84.1 i j _ (X.matrix_linear_eventually_lem_18 w hw).1).comp (X.card_ne_zero_of_mvpoly_poly_lem w hw)

private theorem deriv_sum_eq_lem_70 (X : ComplexAnalyticNs64 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    convexMeasureDef_96 ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have h_step_hyp_13802 := (X.matrix_linear_eventually_lem_18 w hw).1
  have hchain : convexMeasureDef_96 ℂ (fun y => C.G (X.s y)) w v = convexMeasureDef_96 ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (det_ne_zero_lem_84.1 i j _ h_step_hyp_13802).differentiableAt
    have hs := (X.card_ne_zero_of_mvpoly_poly_lem w hw).differentiableAt
    simp only [convexMeasureDef_96, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ h_step_hyp_13802 _

private theorem deriv_eq_lem_396 (X : ComplexAnalyticNs64 C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : complexAnalyticDef_106 g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have h_step_hyp_13802 := (X.matrix_linear_eventually_lem_18 w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.matrix_linear_eq_lem_6810 _ (C.sub h_step_hyp_13802)) (C.f k)).differentiableAt
  have hs := (X.card_ne_zero_of_mvpoly_poly_lem w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw) fun y hy => (X.matrix_linear_eventually_lem_18 y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem deriv_sum_eq_lem_46 (h1 : PolynomialRingsNs994) (h2 : PolynomialRingsNs2000) [DecidableEq d1] [DecidableEq d2] (X : ComplexAnalyticNs64 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    artinGaloisDef_26 X.c i w = convexMeasureDef_96 ℂ X.artinGaloisDef_1108 w (Pi.single i 1) * (X.artinGaloisDef_1108 w)⁻¹ - X.artinGaloisDef_1108 w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.artinGaloisDef_1108 w)⁻¹ := by
  obtain ⟨hK, h_det_ne_zero_hyp_10⟩ := det_ne_zero_lem_132 X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (h_det_ne_zero_hyp_10 w hw)
  have h_step_hyp_4266 : IsAnalyticMatrixMatrixEqPred ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 h_det_ne_zero_hyp_10
  have mvpoly_poly_tot_deg_le_lem_206 := ((h1 ℂ _ X.D).1 _ _ _ X.artinGaloisDef_1108 _ X.convexMeasureDef_704 h_step_hyp_4266).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (h_det_ne_zero_hyp_10 w hw)).1
  have h_step_hyp_16948 : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold artinGaloisDef_26 ComplexAnalyticNs64.c
  rw [mvpoly_poly_tot_deg_le_lem_206, hinv, deriv_sum_eq_lem_70 X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, h_step_hyp_16948, Matrix.one_mul, sub_eq_add_neg]

private theorem complex_analytic_eq_lem_996 (X : ComplexAnalyticNs64 C α ρ a) :
    (∀ j, IsMatrixLinearEqPred582 X.D fun w => X.ξ w j) ∧ IsMatrixEqPred36 X.D X.artinGaloisDef_1108 := by
  have coeff_ne_zero_of_val_lem : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), coeff_ne_zero_of_val_lem _, fun w hw => (X.mvpoly_poly_exists_lem_76 w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), coeff_ne_zero_of_val_lem _, fun w hw => (X.mvpoly_poly_exists_lem_76 w hw).2 (.inr (p, q))⟩⟩

private theorem complex_analytic_eq_lem_712 (h_step_hyp_34306 : MvpolyPolyAnalyticStruct) (h2b : MvpolyPolyAnalyticStruct2) (X : ComplexAnalyticNs64 C α ρ a) (k : complexAnalyticDef_106 g) :
    IsMatrixEqPred36 X.D fun w => C.B k (X.s w) := by
  intro i j
  have h_analytic_hyp_26 : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v core_arithmetic_eq_lem_15176 =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.matrix_linear_eq_lem_6810 v (C.sub core_arithmetic_eq_lem_15176)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.matrix_linear_eventually_lem_18 w hw).1
  have h_ne_zero_hyp_318 : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.abs_ne_zero_of_mvpoly_poly_lem_22.ne
    exact ⟨_, _, X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨polynomial_rings_lt_lem_158, hw0, rfl⟩, h_step_hyp_14068⟩, hRT⟩ := h_step_hyp_34306 (complexAnalyticDef_106 g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen h_analytic_hyp_26 C.artin_galois_eq_lem_7100
    (C.prop_fld_1390 k i j).continuousOn (C.prop_fld_1152 k i j) hT h_ne_zero_hyp_318
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.matrix_linear_eventually_lem_18 w hw).2.2 p
  have h_eq_hyp_9600 := (complex_analytic_eq_lem_996 X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (complexAnalyticDef_106 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 X.abs_ne_zero_of_mvpoly_poly_lem_22.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.analytic_fld (C.f p), h_eq_hyp_9600 (C.f p)⟩) ⟨polynomial_rings_lt_lem_158, hw0, ?_⟩ ?_
  · rw [← hx polynomial_rings_lt_lem_158 hw0]
    exact h_step_hyp_14068
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show zmodDef_250 R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end ComplexAnalyticNs64

theorem complex_analytic_eq_lem_66 : IsComplexAnalyticEqPred18 := by
  intro h1 h2 h0 h_step_hyp_34306 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, h_det_ne_zero_hyp_10⟩ := det_ne_zero_lem_132 X
  have h_mem_hyp_1014 : ∀ w ∈ X.D, (X.artinGaloisDef_1108 w).det ≠ 0 := fun w hw => (X.matrix_linear_eventually_lem_18 w hw).2.1
  have h_step_hyp_4266 : IsAnalyticMatrixMatrixEqPred ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 h_det_ne_zero_hyp_10
  obtain ⟨h_eq_hyp_9600, h_step_hyp_16300⟩ := complex_analytic_eq_lem_996 X
  have hopen : IsOpen X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.artinGaloisDef_1108 _ X.convexMeasureDef_704 h_step_hyp_4266).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [ComplexAnalyticNs64.c, h_mem_hyp_1014 w hw, h_det_ne_zero_hyp_10 w hw]
  · intro u hu
    have hmem := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu
    have diff_det_eq_of_matrix_lem_6 := h_det_ne_zero_hyp_10 _ hmem
    rw [X.val_prod_le_lem u hu] at diff_det_eq_of_matrix_lem_6
    simp only [ComplexAnalyticNs64.c, (X.val u hu).2.2, X.val_prod_le_lem u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6)
  · intro i p q
    have h_step_hyp_43228 : IsMatrixEqPred36 X.D fun w => convexMeasureDef_96 ℂ X.artinGaloisDef_1108 w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.artinGaloisDef_1108 w p q) _ hopen (X.convexMeasureDef_704 p q) (h_step_hyp_16300 p q)
    have h_step_hyp_42754 : ∀ k, IsMatrixLinearEqPred582 X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.analytic_fld _)
        (h_eq_hyp_9600 _)
    have key := complex_analytic_eq_of_matrix_lem_6 h0 (complex_analytic_eq_of_matrix_lem_40 h0 h_step_hyp_43228 (complex_analytic_eq_of_matrix_det_lem_4 h0 h_step_hyp_16300 h_mem_hyp_1014))
      (complex_analytic_eq_of_matrix_lem_40 h0 (complex_analytic_eq_of_matrix_lem_40 h0 h_step_hyp_16300
        (sum_eq_of_matrix_lem_130 h0 h_step_hyp_42754 fun k => complex_analytic_eq_lem_712 h_step_hyp_34306 h2b X k))
        (complex_analytic_eq_of_matrix_det_lem_4 h0 h_step_hyp_16300 h_mem_hyp_1014))
    obtain ⟨P, hP, h_step_hyp_56208⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := deriv_sum_eq_lem_46 h1 h2 X w hw i
    simp only [deriv_eq_lem_396 X w hw] at h
    show zmodDef_250 P (id w) (artinGaloisDef_26 X.c i w p q) = 0
    rw [h]
    exact h_step_hyp_56208 w hw
  · intro w hw i hi
    rw [deriv_sum_eq_lem_46 h1 h2 X w hw i, hi]
    simp

end PureShimura.ComplexAnalyticNs6
