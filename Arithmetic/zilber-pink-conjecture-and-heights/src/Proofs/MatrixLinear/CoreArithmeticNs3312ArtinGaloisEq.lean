import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

section
variable {X κ n : Type} (𝒜 : Subalgebra ℂ (X → ℂ))
theorem matrix_linear_mem_of_mvpoly_poly_lem_130 (Φ : MvPolynomial κ ℂ) {f : X → κ → ℂ} (h : ∀ i, (fun x => f x i) ∈ 𝒜) :
    (fun x => eval (f x) Φ) ∈ 𝒜 := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact 𝒜.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact 𝒜.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact 𝒜.mul_mem hp (h i)
theorem det_mem_of_matrix_lem_10 [Fintype n] [DecidableEq n] {M N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => M x i j) ∈ 𝒜)
    (h' : ∀ i j, (fun x => N x i j) ∈ 𝒜) :
    (fun x => (N x).det) ∈ 𝒜 ∧ ∀ i j, (fun x => (M x * (N x).adjugate) i j) ∈ 𝒜 := by
  let M' : Matrix n n 𝒜 := of fun i j => ⟨_, h i j⟩
  let N' : Matrix n n 𝒜 := of fun i j => ⟨_, h' i j⟩
  let φ : X → 𝒜 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒜.val.toRingHom
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert ((M' * N'.adjugate) i j).2 using 1
    refine funext fun x => ?_
    have e := map_mul (φ x).mapMatrix M' N'.adjugate
    rw [(φ x).map_adjugate] at e
    exact (congrFun (congrFun e i) j).symm
end

def linearRecurrenceDef_62 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def matrixLinearDef_896 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x z : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | DifferentiableAt ℂ f x ∧ fderiv ℂ f x z = 0}
  mul_mem' h h' := ⟨h.1.mul h'.1, by rw [fderiv_mul h.1 h'.1]; simp [h.2, h'.2]⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [fderiv_add h.1 h'.1]; simp [h.2, h'.2]⟩
  algebraMap_mem' a := ⟨differentiableAt_const a, by
    change fderiv ℂ (fun _ : E => a) x z = 0
    simp⟩
theorem fin_place_ideal_lt_lem {f : ℂ → ℂ} (h : AbelianHeightsNs380 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖f u‖ ≤ C * Real.exp (C * u.im) :=
  let ⟨C, hC⟩ := h
  ⟨C, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC I (by simp) (by simp))) (Real.exp_pos _), hC⟩
def matrixLinearDef_1394 : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AbelianHeightsNs380 f}
  mul_mem' h h' := by
    obtain ⟨C, c0, h⟩ := fin_place_ideal_lt_lem h
    obtain ⟨D, d0, h'⟩ := fin_place_ideal_lt_lem h'
    refine ⟨C * D + C + D, fun u h1 h2 => ?_⟩
    have h3 : 0 ≤ C * D := mul_nonneg c0 d0
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (h u h1 h2) (h' u h1 h2) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  add_mem' h h' := by
    obtain ⟨C, c0, h⟩ := fin_place_ideal_lt_lem h
    obtain ⟨D, d0, h'⟩ := fin_place_ideal_lt_lem h'
    refine ⟨C + D, fun u h1 h2 => (norm_add_le _ _).trans ?_⟩
    rw [add_mul C D (Real.exp _)]
    exact add_le_add ((h u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) c0))
      ((h' u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) d0))
  algebraMap_mem' a := ⟨‖a‖, fun u _ h2 => le_mul_of_one_le_right (norm_nonneg a)
    (Real.one_le_exp (mul_nonneg (norm_nonneg a) (by linarith)))⟩

theorem matrix_linear_exists_lem_1516 : IsComplexAnalyticEqPred256 := by
  intro u1 n0 val_fld_3594 complex_analytic_prop_of_mvpoly_poly_lem_14 G d _ h S Γ IsPrimeAbsMemPred s artinGaloisDef_1108 a polynomial_rings_iff_lem_290 conn hG hE hs hg ha diff_det_eq_of_matrix_lem_6 hS schemes_curves_eq_lem_1218 k Φ hΦ hinv
  obtain ⟨F, hF⟩ : ∃ F : WittSubspaceNs134 G d (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) → ℂ, F = fun p =>
    eval (fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => ((of fun i j => p.2.2 (i, j)) * (IsPrimeAbsMemPred p.2.1).adjugate : AbelianHeightsNs14 G ℂ) x.1 x.2) Φ := ⟨_, rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ (fun p : WittSubspaceNs134 G d (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) => (IsPrimeAbsMemPred p.2.1).det) p := by
    intro p hp
    have h1 := det_mem_of_matrix_lem_10 (linearRecurrenceDef_62 p) (M := fun p => of fun i j => p.2.2 (i, j)) (N := fun p => IsPrimeAbsMemPred p.2.1)
      (fun i j => analyticAt_pi_iff.1 (analyticAt_snd.comp analyticAt_snd) (i, j))
      fun i j => ((hG p hp).1 i j _ rfl).comp (f := fun p : WittSubspaceNs134 G d (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) => p.2.1)
        (analyticAt_fst.comp analyticAt_snd)
    exact ⟨hF ▸ matrix_linear_mem_of_mvpoly_poly_lem_130 (linearRecurrenceDef_62 p) Φ fun x => h1.2 x.1 x.2, h1.1⟩
  have ex : ∀ β, Lift h S β → AbelianHeightsNs380 (fun u => F (β u)) ∧ AbelianHeightsNs380 fun u => (IsPrimeAbsMemPred (β u).2.1).det ^ 2 := by
    intro β hβ
    have h1 := det_mem_of_matrix_lem_10 matrixLinearDef_1394 (M := fun u => of fun i j => (β u).2.2 (i, j)) (N := fun u => IsPrimeAbsMemPred (β u).2.1)
      (fun i j => (hE β hβ i j).2) fun i j => (hE β hβ i j).1
    exact ⟨hF ▸ matrix_linear_mem_of_mvpoly_poly_lem_130 matrixLinearDef_1394 Φ fun x => h1.2 x.1 x.2, matrixLinearDef_1394.pow_mem h1.1 2⟩
  have core_arithmetic_iff_lem_206 : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, IsAbsEqPred26 γ p.2) = F p ∧ (IsPrimeAbsMemPred (IsAbsEqPred26 γ p.2).1).det ^ 2 = (IsPrimeAbsMemPred p.2.1).det ^ 2 := by
    intro γ hγ p hp
    obtain ⟨ε, e1, e2⟩ := (hG p hp).2 γ hγ
    have d1 : (complexAnalyticDef_30 ℂ γ).det ^ 2 = 1 := by
      have h1 := congrArg (Int.castRingHom ℂ) (Int.isUnit_sq (SymplecticGroup.symplectic_det γ.2))
      rwa [map_pow, map_one, RingHom.map_det] at h1
    have d2 : (complexAnalyticDef_30 ℂ γ).adjugate = (complexAnalyticDef_30 ℂ γ).det • complexAnalyticDef_30 ℂ γ⁻¹ := by
      rw [← Matrix.mul_one (adjugate _), ← matrix_eq_lem_334, ← mul_inv_cancel γ, matrix_eq_lem_660, ← Matrix.mul_assoc, adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    refine ⟨?_, by
      rw [IsAbsEqPred26, e2, det_smul, det_mul, mul_pow, mul_pow, pow_right_comm, e1, d1, one_pow, one_mul, one_mul]⟩
    rw [hF]
    simp only [IsAbsEqPred26, e2, adjugate_smul, adjugate_mul_distrib, d2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc]
    rw [artin_galois_eq_zero_of_mvpoly_poly_lem_26 hΦ, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hΦ, pow_right_comm, pow_mul, pow_mul, e1, d1, one_pow, one_pow, one_mul, one_mul]
    exact hinv _ ⟨p, hp, rfl⟩ _ (Γ.inv_mem hγ)
  obtain ⟨P, hP, hP'⟩ := complex_analytic_prop_of_mvpoly_poly_lem_14 G d _ h S Γ polynomial_rings_iff_lem_290 F (fun p hp => (matrix_linear_eq_lem_6810 p hp).1) (fun γ hγ p hp => (core_arithmetic_iff_lem_206 γ hγ p hp).1)
    fun β hβ => (ex β hβ).1
  obtain ⟨Q, hQ, hQ'⟩ := complex_analytic_prop_of_mvpoly_poly_lem_14 G d _ h S Γ polynomial_rings_iff_lem_290 (fun p => (IsPrimeAbsMemPred p.2.1).det ^ 2) (fun p hp => (matrix_linear_eq_lem_6810 p hp).2.pow 2)
    (fun γ hγ p hp => (core_arithmetic_iff_lem_206 γ hγ p hp).2) fun β hβ => (ex β hβ).2
  have g1 : IsAnalyticMatrixMatrixEqPred ℂ (fun w => IsPrimeAbsMemPred (s w)) {a} := by
    intro i j x hx
    rw [hx]
    exact AnalyticAt.comp (g := fun v => IsPrimeAbsMemPred v i j) (f := s) ((hG _ hS.self_of_nhds).1 i j (s a) rfl) hs
  obtain ⟨g2, -, coreArithmeticDef_2204⟩ := (u1 ℂ _ {a}).2.2 _ _ g1
  have artin_galois_eq_lem_10278 := ((u1 ℂ _ {a}).1 _ _ _ _ _ hg (coreArithmeticDef_2204 (by rintro _ rfl; rwa [← ha]))).1
  have hD := hS.and ((g2 a rfl).continuousAt.eventually_ne (by rwa [← ha]))
  have e : ∀ w, eval (fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => (artinGaloisDef_1108 w * (IsPrimeAbsMemPred (s w))⁻¹ : AbelianHeightsNs14 G ℂ) x.1 x.2) Φ =
      F (w, s w, fun x => artinGaloisDef_1108 w x.1 x.2) * ((IsPrimeAbsMemPred (s w)).det ^ 2)⁻¹ ^ k := fun w => by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [artin_galois_eq_zero_of_mvpoly_poly_lem_26 hΦ, hF, mul_comm, pow_mul, inv_pow]
    rfl
  have key := schemes_curves_eq_lem_1218 (fun w => eval (fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => (artinGaloisDef_1108 w * (IsPrimeAbsMemPred (s w))⁻¹ : AbelianHeightsNs14 G ℂ) x.1 x.2) Φ)
    (matrix_linear_mem_of_mvpoly_poly_lem_130 (linearRecurrenceDef_62 a) Φ fun x => artin_galois_eq_lem_10278 x.1 x.2 a rfl) ⟨_, hD, by
      obtain ⟨linear_recurrence_eq_lem_486, -, -, linear_recurrence_eq_lem_500, -⟩ := n0 (d → ℂ) d
        {w | (w, s w, fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => artinGaloisDef_1108 w x.1 x.2) ∈ S ∧ (IsPrimeAbsMemPred (s w)).det ≠ 0} id
      have a2 := linear_recurrence_eq_lem_500 (fun w => (IsPrimeAbsMemPred (s w)).det ^ 2)
        ⟨Q, hQ, fun w hw => hQ' (w, s w, fun x => artinGaloisDef_1108 w x.1 x.2) hw.1⟩ fun w hw => pow_ne_zero 2 hw.2
      have h1 := linear_recurrence_eq_lem_486 Bool (fun w b => cond b (F (w, s w, fun x => artinGaloisDef_1108 w x.1 x.2)) ((IsPrimeAbsMemPred (s w)).det ^ 2)⁻¹)
        (MvPolynomial.X true * MvPolynomial.X false ^ k) (by
          rintro (_ | _)
          · simp only [cond_false]; exact a2
          · simp only [cond_true]; exact ⟨P, hP, fun w hw => hP' (w, s w, fun x => artinGaloisDef_1108 w x.1 x.2) hw.1⟩)
      simp only [map_mul, map_pow, MvPolynomial.eval_X, cond_true, cond_false, ← e] at h1
      exact h1⟩
    ((eventually_all.2 fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => (artin_galois_eq_lem_10278 x.1 x.2 a rfl).eventually_analyticAt).mono fun w hw z hz =>
      (matrix_linear_mem_of_mvpoly_poly_lem_130 (matrixLinearDef_896 w z) Φ fun x => ⟨(hw x).differentiableAt, congrFun (congrFun hz x.1) x.2⟩).2)
  rintro _ ⟨p, hp, rfl⟩
  refine sub_eq_zero.1 ((congrArg (· - _) (congrFun hF p).symm).trans (val_fld_3594 G d _ h S Γ polynomial_rings_iff_lem_290 conn
    (fun p => F p - (IsPrimeAbsMemPred p.2.1).det ^ (2 * k) * eval (fun x => (1 : AbelianHeightsNs14 G ℂ) x.1 x.2) Φ)
    (fun p hp => ((matrix_linear_eq_lem_6810 p hp).1.sub (((matrix_linear_eq_lem_6810 p hp).2.pow _).mul analyticAt_const)).restrictScalars)
    ⟨a, fun w => (s w, fun x => artinGaloisDef_1108 w x.1 x.2),
      hs.continuousAt.prodMk (continuousAt_pi.2 fun x => (hg x.1 x.2 a rfl).continuousAt),
      (hD.and key).mono fun w hw => ⟨hw.1.1, ?_⟩⟩ p hp))
  have h1 := hw.2
  beta_reduce at h1 ⊢
  rw [e, ← ha, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6)] at h1
  rw [← h1, pow_mul, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hw.1.2), one_pow, mul_one, sub_self]

def matrixLinearDef_526 (g r : ℕ) : AbelianHeightsNs14 (g + r) ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ where
  toFun := artin_galois_mem_lem_1100
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem inj_eq_lem_324 : artin_galois_mem_lem_1100 (1 : AbelianHeightsNs14 (g + r) ℂ) = 1 :=
  submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)

theorem submodule_iff_lem_54 : IsComplexAnalyticEqPred140 := by
  intro u1 core_arithmetic_eq_lem_20322 m1 g r d _ _ 𝔫 c a hc h1 hU A hA
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ), ∀ A, A ∈ W ↔ PolynomialRingsNs660 A ∧ (∀ j, A *ᵥ low ℂ g j = 0) ∧
      (∀ z : AbelianHeightsNs14 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → artin_galois_mem_lem_1100 A ∈ cen (OptimalSubvarieties.toC z)) ∧
      ∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, artin_galois_mem_lem_1100 A * b - b * artin_galois_mem_lem_1100 A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 :=
    ⟨submoduleDef_240 _ ℂ ⊓ ((⨅ j, LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) ⊓
      ((⨅ (z : AbelianHeightsNs14 g ℚ) (_ : ∀ b ∈ 𝔫, z * b = b * z), cen (OptimalSubvarieties.toC z)) ⊓
        ⨅ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, (OptimalSubvarieties.core_arithmetic_le_lem 𝔫).comap (LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b)).comap (matrixLinearDef_526 g r)),
      fun A => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; rfl⟩
  have polynomial_rings_prop_lem_664 : ∀ {m n : Type} {f : (d → ℂ) → Matrix m n ℂ}, IsAnalyticMatrixMatrixEqPred ℂ f {a} → ∀ i j, DifferentiableAt ℂ (fun y => f y i j) a :=
    fun h i j => (h i j a rfl).differentiableAt
  have ac : ∀ {m n : Type} (x : Matrix m n ℂ), IsAnalyticMatrixMatrixEqPred ℂ (fun _ : d → ℂ => x) {a} := fun _ _ _ => analyticOnNhd_const
  have supp_coeff_eq_lem_16 : ∀ {m n : Type} (x : Matrix m n ℂ) z, convexMeasureDef_96 ℂ (fun _ : d → ℂ => x) a z = 0 := fun x z => by
    ext i j; simp [convexMeasureDef_96]
  have hD : ∀ z, convexMeasureDef_96 ℂ c a z ∈ W := fun z => by
    refine (hW _).2 ⟨?_, fun j => ?_, fun y hy => ?_, fun b hb => ?_⟩
    · have t1 : IsAnalyticMatrixMatrixEqPred ℂ (fun y => (c y)ᵀ) {a} := fun i j => hc j i
      obtain ⟨t2, matrix_linear_le_lem_2088⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac (J (Fin (g + r)) ℂ))
      obtain ⟨matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 hc
      have matrix_linear_prop_lem_1706 := matrix_linear_mem_of_diff_submodule_lem ⊥ (polynomial_rings_prop_lem_664 matrix_linear_lt_lem_352) (J (Fin (g + r)) ℂ)
        (hU.mono fun w hw => sub_eq_zero.2 (SymplecticGroup.mem_iff'.1 hw.1)) z
      rw [matrix_linear_eq_lem_12402 a rfl, matrix_linear_le_lem_2088 a rfl, supp_coeff_eq_lem_16, h1, Matrix.mul_zero, add_zero, Matrix.mul_one, transpose_one, Matrix.one_mul] at matrix_linear_prop_lem_1706
      exact matrix_linear_prop_lem_1706
    · have t1 : ∀ᶠ w in 𝓝 a, c w (.inl (Fin.natAdd g j)) (.inl (Fin.natAdd g j)) ≠ -1 :=
        (hc _ _ a rfl).continuousAt.eventually_ne (by rw [h1, one_apply_eq]; norm_num)
      refine matrix_linear_mem_of_diff_submodule_lem (LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) (polynomial_rings_prop_lem_664 hc) 1 ((hU.and t1).mono fun w hw => ?_) z
      change (c w - 1) *ᵥ low ℂ g j = 0
      rw [sub_mulVec, one_mulVec, sub_eq_zero]
      refine (hw.1.2.1 j).resolve_right fun h => hw.2 ?_
      simpa [low] using congrFun h (.inl (Fin.natAdd g j))
    · exact matrix_linear_mem_of_diff_submodule_lem ((cen (OptimalSubvarieties.toC y)).comap (matrixLinearDef_526 g r)) (polynomial_rings_prop_lem_664 hc) 0 (hU.mono fun w hw => by
        rw [sub_zero]; exact matrix_linear_iff_lem_1120.2 (hw.2.2.1 y hy).symm) z
    · have t0 : artin_galois_mem_lem_1100 (c a) = 1 := by rw [h1, inj_eq_lem_324]
      have t1 : IsAnalyticMatrixMatrixEqPred ℂ (fun y => artin_galois_mem_lem_1100 (c y)) {a} := fun i j => hc _ _
      have matrix_linear_eq_lem_1684 : (artin_galois_mem_lem_1100 (c a)).det ≠ 0 := by rw [t0, det_one]; exact one_ne_zero
      obtain ⟨t2, matrix_linear_le_lem_2088⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac b)
      obtain ⟨matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 (((u1 ℂ _ {a}).2.2 _ _ t1).2.2 (by rintro _ rfl; exact matrix_linear_eq_lem_1684))
      have matrix_linear_prop_lem_1706 := matrix_linear_mem_of_diff_submodule_lem (OptimalSubvarieties.core_arithmetic_le_lem 𝔫) (polynomial_rings_prop_lem_664 matrix_linear_lt_lem_352) 0 (hU.mono fun w hw => by rw [sub_zero]; exact hw.2.2.2 b hb) z
      rw [matrix_linear_eq_lem_12402 a rfl, matrix_linear_le_lem_2088 a rfl, (core_arithmetic_eq_lem_20322 ℂ _ _ _ a z t1 matrix_linear_eq_lem_1684).1, supp_coeff_eq_lem_16, t0, inv_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul,  Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg] at matrix_linear_prop_lem_1706
      exact matrix_linear_prop_lem_1706
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (hW A).1 ((Submodule.span_le (p := W)).2 (by
    rintro _ ⟨i, rfl⟩
    simpa only [artinGaloisDef_26, h1, inv_one, Matrix.mul_one, SetLike.mem_coe] using hD (Pi.single i 1)) hA)
  obtain ⟨x, v, S, s1, s2, rfl⟩ := ((m1 g r).2.1 ℂ A 0).1 ⟨linear_recurrence_eq_lem_486, fun j => by rw [linear_recurrence_eq_lem_500, neg_zero, zero_smul]⟩
  rw [matrix_linear_eq_lem_12902 m1] at linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  exact ⟨x, v, S, s1, s2, rfl, fun z hz => (matrix_linear_iff_lem_1120.1 (linear_recurrence_eq_lem_320 z hz)).symm, linear_recurrence_eq_lem_844⟩

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
