module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart4
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart3
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq670

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem matrix_linear_eq_of_matrix_lem_1294 {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem matrix_linear_eq_of_matrix_lem_278 (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem matrix_linear_prop_of_matrix_lem_14 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [matrix_linear_eq_of_matrix_lem_278]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, matrix_linear_eq_of_matrix_lem_1294 hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def matrixDef_366 (U : Matrix (Fin g) (Fin g) ℤ) :
    (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ where
  toFun := matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [matrixDef_718]
    | some p =>
      simp only [matrixDef_718, Option.elim_some, Pi.add_apply, matrixDef_182, IsMatrixSumLePred2, matrixMatrixDef_178, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [matrixDef_718]
    | some p =>
      simp only [matrixDef_718, Option.elim_some, Pi.smul_apply, matrixDef_182, IsMatrixSumLePred2, matrixMatrixDef_178,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem cont_deriv_eq_of_matrix_lem (U : Matrix (Fin g) (Fin g) ℤ) (x : matrixDef_596 g → ℂ) :
    fderiv ℂ (matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (matrixDef_366 U) :=
  (LinearMap.toContinuousLinearMap (matrixDef_366 U)).fderiv

private def zmodDef_214 (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem zmod_eq_lem_318 (M : ℕ) [NeZero M] (x : ℤ) : ((zmodDef_214 M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [zmodDef_214]

private theorem matrix_linear_eq_lem_2280 {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = zmodDef_214 M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [zmodDef_214, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def matrixMatrixDef_76 (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => zmodDef_214 M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem matrix_linear_eq_of_matrix_lem_1110 (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((matrixMatrixDef_76 M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  zmod_eq_lem_318 M _

private theorem matrix_linear_eq_of_matrix_lem_1386 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : matrixMatrixDef_76 M A (matrixMatrixDef_76 M B a) = a := by
  funext i
  symm
  refine matrix_linear_eq_lem_2280 ?_
  have hs : (A *ᵥ fun k => ((matrixMatrixDef_76 M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((matrixMatrixDef_76 M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (matrix_linear_eq_of_matrix_lem_1110 M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def matrixDef_436 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := matrixMatrixDef_76 M A
  invFun := matrixMatrixDef_76 M B
  left_inv a := matrix_linear_eq_of_matrix_lem_1386 M hBA a
  right_inv a := matrix_linear_eq_of_matrix_lem_1386 M hAB a

private theorem matrix_linear_eq_of_matrix_lem_1372 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (matrixMatrixDef_76 M A a j : ℕ) % (M / 2) = (matrixMatrixDef_76 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have matrix_linear_eq_lem_662 : 4 * m / 4 = m := by omega
  rw [e2, matrix_linear_eq_lem_662] at h ⊢
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (polynomial_rings_eq_of_mvpoly_poly_lem_560 k)])
  have hx : ((matrixMatrixDef_76 (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (matrix_linear_eq_of_matrix_lem_1110 (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((matrixMatrixDef_76 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (matrix_linear_eq_of_matrix_lem_1110 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((matrixMatrixDef_76 (4 * m) A a j : ℕ) : ℤ) ≡ (((matrixMatrixDef_76 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((matrixMatrixDef_76 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (matrixMatrixDef_76 2 A s j : ℕ) * m < 2 * m := by
    have := (matrixMatrixDef_76 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem matrix_linear_eq_of_matrix_lem_456 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (matrixMatrixDef_76 M A a j : ℕ) % 2 = (matrixMatrixDef_76 M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((matrixMatrixDef_76 M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (matrix_linear_eq_of_matrix_lem_1110 M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem matrix_linear_ne_zero_lem_688 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem matrix_linear_eq_lem_10616 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    matrixLinearDef_1310 M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, matrixLinearDef_1310, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem matrix_linear_eq_of_matrix_lem_1030 (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem matrix_linear_eq_of_matrix_lem_998 (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem matrix_linear_eq_of_matrix_det_lem_158 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : MatrixLinearNs1210 g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have h_step_hyp_14246 : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have h_matrix_eq_hyp_22 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_step_hyp_16948 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := matrix_linear_eq_of_matrix_lem_1294 (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_step_hyp_29420 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_step_hyp_1452 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := matrix_linear_eq_of_matrix_lem_1294 (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_step_hyp_52186 : ∀ c : CoreArithmeticNs3768 g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      matrixSumMatrixDef_30 s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * matrixDef_900 s M τ z (matrixMatrixDef_76 M U⁻¹ c.1, matrixMatrixDef_76 M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := matrix_exists_lem_310 hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (matrixMatrixDef_76 M U⁻¹ c.1, matrixMatrixDef_76 M Uᵀ c.2) :=
      Prod.ext (funext fun j => matrix_linear_eq_lem_2280 (hd j).1) (funext fun j => matrix_linear_eq_lem_2280 (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using h_step_hyp_52186
  have h_det_eq_hyp_18 : (U.map ((↑) : ℤ → ℂ)).det = matrixLinearDef_1310 M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, matrix_linear_ne_zero_lem_688 hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = matrixLinearDef_1310 M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have coeff_ne_zero_of_val_lem : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, coeff_ne_zero_of_val_lem, matrix_linear_ne_zero_lem_688          hM]
  have h_matrix_det_eq_zero_hyp := det_deriv_eq_of_matrix_lem_2 hU 0
  rw [cont_deriv_eq_of_matrix_lem] at h_matrix_det_eq_zero_hyp
  refine ⟨{
    map := matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (matrix_linear_eq_of_matrix_lem_120 U).contDiffOn
    mapsTo := fun x hx => by
      change Siegel (matrixDef_182 _)
      rw [core_arithmetic_eq_of_matrix_lem_644 hsym]
      exact matrix_linear_prop_of_matrix_lem_14 hVU hx
    surjOn := fun y hy => by
      change Siegel (matrixDef_182 y) at hy
      refine ⟨matrixDef_718 (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change Siegel (matrixDef_182 _)
        rw [core_arithmetic_eq_of_matrix_lem_644 h_step_hyp_29420]
        exact matrix_linear_prop_of_matrix_lem_14 hUV hy
      · have hy' : matrixMatrixDef_178 (matrixDef_182 y) = fun p => y (some p) :=
          inj_eq_lem_530 (core_arithmetic_eq_of_matrix_lem_454 (matrix_exists_lem_10 _))
        funext o
        cases o with
        | none => simp [matrixDef_718]
        | some p =>
          change matrixMatrixDef_178 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixDef_182 (matrixDef_718 _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [core_arithmetic_eq_of_matrix_lem_644 h_step_hyp_29420, h_step_hyp_1452, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    prop_fld_2376 := fun x => core_arithmetic_eq_of_matrix_lem_644 hsym _ x.1
    map_none := fun x => core_arithmetic_eq_of_matrix_lem_500 _ _ x.1
    polynomial_rings_ne_zero_lem_186 := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (matrixDef_436 M hVU hUV) (matrixDef_436 M h_step_hyp_14246 h_matrix_eq_hyp_22)
    val_fld_912 := Equiv.prodCongr (matrixDef_436 2 hVU hUV) (matrixDef_436 2 h_step_hyp_14246 h_matrix_eq_hyp_22)
    exponent := fun c => 8 * M * kf c
    val_fld_808 := if LinearMap.det ((LinearMap.toContinuousLinearMap (matrixDef_366 U) :
        (matrixDef_596 g → ℂ) →L[ℂ] matrixDef_596 g → ℂ) : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) = 1 then 0
      else 4 * M ^ 2
    val_fld_1910 := if U.det = 1 then 0 else 4 * M ^ 2
    prop_fld_594 := fun a s h j =>
      ⟨matrix_linear_eq_of_matrix_lem_1372 h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, matrix_linear_eq_of_matrix_lem_1372 h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    prop_fld_1462 := fun a b h j =>
      ⟨matrix_linear_eq_of_matrix_lem_456 (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        matrix_linear_eq_of_matrix_lem_456 (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    sum_eq_of_matrix_lem_112 := fun τ hτ c => by
      have hτ' := matrix_linear_prop_of_matrix_lem_14 hVU hτ
      have h0 := combinatorics_graph_eq_of_matrix_lem_124 hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [h_step_hyp_16948] at h0
      rw [matrixDef_668, matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900, h0,
        matrix_linear_eq_of_matrix_lem_1030, matrix_linear_eq_of_matrix_lem_998, hkf, matrix_linear_eq_lem_10616 hM,
        mul_one]
      rfl
    matrix_det_eq_lem_366 := fun τ hτ E => by
      have hτ' := matrix_linear_prop_of_matrix_lem_14 hVU hτ
      have artin_galois_le_lem_3434 : ∀ i j, matrixDef_900 {j} M τ 0 (E i) = matrixLinearDef_1310 M ^ (8 * M * kf (E i)) *
          ∑ k, matrixDef_900 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (matrixMatrixDef_76 M U⁻¹ (E i).1, matrixMatrixDef_76 M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := sum_eq_of_matrix_lem_126 hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [h_step_hyp_16948] at h1
        rw [matrixDef_900, h1, matrix_linear_eq_of_matrix_lem_1030, matrix_linear_eq_of_matrix_lem_998,
          matrix_linear_eq_lem_10616 hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have h_eq_hyp_8270 : (Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          matrixLinearDef_1310 M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => matrixDef_900 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (matrixMatrixDef_76 M U⁻¹ (E i).1, matrixMatrixDef_76 M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, artin_galois_le_lem_3434, Matrix.mul_apply]
        rfl
      rw [matrixDetMatrixDef_14, matrixDetMatrixDef_14, h_eq_hyp_8270, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, h_det_eq_hyp_18, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    det_deriv_eq_fld := fun x => by
      rw [cont_deriv_eq_of_matrix_lem, one_pow, mul_one]
      exact hvol _ h_matrix_det_eq_zero_hyp }, fun τ => rfl⟩

end Arithmetic2.AbelianHeights
