module
public import Proofs.Matrix.MatrixDetLinearMap12
public import Proofs.Matrix.MatrixComplexFinsetEq5
public import Proofs.Matrix.MatrixDetLinearMapEq4
public import Proofs.Matrix.MatrixComplexExp7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem aux_eq_lem_14822 {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem complex_of_matrix_lem_18 (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem complex_of_matrix_lem_5 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    AuxNs1421 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [complex_of_matrix_lem_18]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, aux_eq_lem_14822 hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def matrixLinearMapRingHomDef_6 (U : Matrix (Fin g) (Fin g) ℤ) :
    (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ where
  toFun := matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [matrixComplexDef_155]
    | some p =>
      simp only [matrixComplexDef_155, Option.elim_some, Pi.add_apply, matrixDef_67, matrixComplexSumDef_14, matrixComplexDef_112, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [matrixComplexDef_155]
    | some p =>
      simp only [matrixComplexDef_155, Option.elim_some, Pi.smul_apply, matrixDef_67, matrixComplexSumDef_14, matrixComplexDef_112,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem linear_map_complex_of_matrix_lem (U : Matrix (Fin g) (Fin g) ℤ) (x : optionDef_95 g → ℂ) :
    fderiv ℂ (matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (matrixLinearMapRingHomDef_6 U) :=
  (LinearMap.toContinuousLinearMap (matrixLinearMapRingHomDef_6 U)).fderiv

private def zmodDef_153 (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem aux_lem_8904 (M : ℕ) [NeZero M] (x : ℤ) : ((zmodDef_153 M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [zmodDef_153]

private theorem aux_eq_lem_2847 {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = zmodDef_153 M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [zmodDef_153, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def matrixDef_66 (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => zmodDef_153 M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem of_matrix_lem_300 (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((matrixDef_66 M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  aux_lem_8904 M _

private theorem eq_of_matrix_lem_912 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : matrixDef_66 M A (matrixDef_66 M B a) = a := by
  funext i
  symm
  refine aux_eq_lem_2847 ?_
  have hs : (A *ᵥ fun k => ((matrixDef_66 M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((matrixDef_66 M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (of_matrix_lem_300 M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def matrixDef_163 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := matrixDef_66 M A
  invFun := matrixDef_66 M B
  left_inv a := eq_of_matrix_lem_912 M hBA a
  right_inv a := eq_of_matrix_lem_912 M hAB a

private theorem eq_of_matrix_lem_898 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (matrixDef_66 M A a j : ℕ) % (M / 2) = (matrixDef_66 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have aux_sym_755 : 4 * m / 4 = m := by omega
  rw [e2, aux_sym_755] at h ⊢
  have aux_sym_4595 : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (aux_sym_4595 k)])
  have hx : ((matrixDef_66 (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (of_matrix_lem_300 (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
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
  have hy : (m : ℤ) * ((matrixDef_66 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (of_matrix_lem_300 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((matrixDef_66 (4 * m) A a j : ℕ) : ℤ) ≡ (((matrixDef_66 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((matrixDef_66 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (matrixDef_66 2 A s j : ℕ) * m < 2 * m := by
    have := (matrixDef_66 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem eq_of_matrix_lem_298 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (matrixDef_66 M A a j : ℕ) % 2 = (matrixDef_66 M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((matrixDef_66 M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (of_matrix_lem_300 M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem aux_eq_lem_13286 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem exp_eq_lem_84 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    auxDef_11426 M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, auxDef_11426, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem of_matrix_lem_280 (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem complex_of_matrix_lem_55 (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem complex_eq_of_matrix_det_lem_10 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : AuxStruct158 g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have h_step_12563 : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have h_step_42054 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_step_14939 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := aux_eq_lem_14822 (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_step_25990 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_step_1238 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := aux_eq_lem_14822 (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_step_46198 : ∀ c : aux_sym_10374 g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      matrixComplexMultisetDef_5 s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * matrixComplexMultisetDef_6 s M τ z (matrixDef_66 M U⁻¹ c.1, matrixDef_66 M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := matrix_complex_exists_lem_7 hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (matrixDef_66 M U⁻¹ c.1, matrixDef_66 M Uᵀ c.2) :=
      Prod.ext (funext fun j => aux_eq_lem_2847 (hd j).1) (funext fun j => aux_eq_lem_2847 (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using h_step_46198
  have h_step_43057 : (U.map ((↑) : ℤ → ℂ)).det = auxDef_11426 M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, aux_eq_lem_13286 hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = auxDef_11426 M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have aux_sym_8036 : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, aux_sym_8036, aux_eq_lem_13286          hM]
  have h_step_5008 := det_linear_map_eq_of_matrix_lem_4 hU 0
  rw [linear_map_complex_of_matrix_lem] at h_step_5008
  refine ⟨{
    map := matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (complex_of_matrix_lem_6 U).contDiffOn
    mapsTo := fun x hx => by
      change AuxNs1421 (matrixDef_67 _)
      rw [eq_of_matrix_complex_lem_218 hsym]
      exact complex_of_matrix_lem_5 hVU hx
    surjOn := fun y hy => by
      change AuxNs1421 (matrixDef_67 y) at hy
      refine ⟨matrixComplexDef_155 (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change AuxNs1421 (matrixDef_67 _)
        rw [eq_of_matrix_complex_lem_218 h_step_25990]
        exact complex_of_matrix_lem_5 hUV hy
      · have hy' : matrixComplexDef_112 (matrixDef_67 y) = fun p => y (some p) :=
          aux_injective_lem_379 (eq_of_matrix_complex_lem_151 (of_complex_lem_51 _))
        funext o
        cases o with
        | none => simp [matrixComplexDef_155]
        | some p =>
          change matrixComplexDef_112 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixDef_67 (matrixComplexDef_155 _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [eq_of_matrix_complex_lem_218 h_step_25990, h_step_1238, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    fld_2967 := fun x => eq_of_matrix_complex_lem_218 hsym _ x.1
    map_none := fun x => eq_of_matrix_complex_lem_167 _ _ x.1
    aux_sym_4023 := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (matrixDef_163 M hVU hUV) (matrixDef_163 M h_step_12563 h_step_42054)
    fld_424 := Equiv.prodCongr (matrixDef_163 2 hVU hUV) (matrixDef_163 2 h_step_12563 h_step_42054)
    exponent := fun c => 8 * M * kf c
    fld_377 := if LinearMap.det ((LinearMap.toContinuousLinearMap (matrixLinearMapRingHomDef_6 U) :
        (optionDef_95 g → ℂ) →L[ℂ] optionDef_95 g → ℂ) : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) = 1 then 0
      else 4 * M ^ 2
    fld_849 := if U.det = 1 then 0 else 4 * M ^ 2
    fld_809 := fun a s h j =>
      ⟨eq_of_matrix_lem_898 h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, eq_of_matrix_lem_898 h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    fld_1841 := fun a b h j =>
      ⟨eq_of_matrix_lem_298 (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        eq_of_matrix_lem_298 (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    aux_sym_3965 := fun τ hτ c => by
      have hτ' := complex_of_matrix_lem_5 hVU hτ
      have h0 := complex_of_matrix_lem_60 hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [h_step_14939] at h0
      rw [matrixComplexDef_138, matrixComplexDef_138, eq_of_matrix_complex_lem_196, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6, h0,
        of_matrix_lem_280, complex_of_matrix_lem_55, hkf, exp_eq_lem_84 hM,
        mul_one]
      rfl
    aux_sym_10466 := fun τ hτ E => by
      have hτ' := complex_of_matrix_lem_5 hVU hτ
      have aux_sym_10077 : ∀ i j, matrixComplexMultisetDef_6 {j} M τ 0 (E i) = auxDef_11426 M ^ (8 * M * kf (E i)) *
          ∑ k, matrixComplexMultisetDef_6 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (matrixDef_66 M U⁻¹ (E i).1, matrixDef_66 M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := complex_sum_of_matrix_lem_5 hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [h_step_14939] at h1
        rw [matrixComplexMultisetDef_6, h1, of_matrix_lem_280, complex_of_matrix_lem_55,
          exp_eq_lem_84 hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have h_step_47478 : (Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          auxDef_11426 M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => matrixComplexMultisetDef_6 {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (matrixDef_66 M U⁻¹ (E i).1, matrixDef_66 M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, aux_sym_10077, Matrix.mul_apply]
        rfl
      rw [matrixDetComplexDef_47, matrixDetComplexDef_47, h_step_47478, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, h_step_43057, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    det_linear_map_fld := fun x => by
      rw [linear_map_complex_of_matrix_lem, one_pow, mul_one]
      exact hvol _ h_step_5008 }, fun τ => rfl⟩

end aux_sym_5167.aux_sym_6953
