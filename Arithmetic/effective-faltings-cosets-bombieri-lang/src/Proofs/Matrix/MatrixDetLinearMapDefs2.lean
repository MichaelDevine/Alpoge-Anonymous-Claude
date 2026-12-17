import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure AuxNs393 (ν : Type) [Fintype ν] where
  map : auxDef_5114 ν ≃ₗ[ℝ] auxDef_5114 ν
  aux_sym_8482 : (ν → ℤ) × (ν → ℤ)
  fld_401 : ∀ l, ∃ l', map (aux_sym_1429 l) = aux_sym_1429 l'
  fld_43 : ∀ l, ∃ l', map.symm (aux_sym_1429 l) = aux_sym_1429 l'
  sym_map : ∀ a b, auxDef_850 (map a) (map b) = auxDef_850 a b

def AuxNs393.AuxNs4634 (T : AuxNs393 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a,
    matrixComplexDef_131 W (T.map a) = A *ᵥ matrixComplexDef_131 Ω a) ∧
    ∀ a, matrixComplexDef_110 Ω a = κ * aux_decl_655 1 (aux_decl_185 2 T.aux_sym_8482) (matrixComplexDef_110 W) (T.map a)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem aux_lem_92 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem aux_eq_lem_15961 {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem aux_sym_6487 {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem eq_of_matrix_lem_869 (U : Matrix ν ν ℤ) (x : ν → ℝ) :
    complexDef_592 (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ complexDef_592 x := by
  funext i
  simp [complexDef_592, mulVec, dotProduct]

private theorem of_matrix_lem_77 {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 :=
    fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem of_matrix_lem_150 (h : AuxNs628 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    AuxNs628 (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem of_matrix_det_lem_65 (h : AuxNs628 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    AuxNs628 ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := aux_lem_92 hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, aux_eq_lem_15961 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_complex_eq_lem_41 (h : AuxNs628 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, AuxNs628 W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, of_matrix_lem_150 h hS.neg, ?_⟩
  ext i j
  simp

theorem matrix_complex_eq_of_det_lem (h : AuxNs628 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, AuxNs628 W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := aux_lem_92 hU
  refine ⟨_, of_matrix_det_lem_65 h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, aux_eq_lem_15961 h2,
    transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem matrix_complex_exists_lem_6 {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : AuxNs393 ν, ∀ Ω : Matrix ν ν ℂ, AuxNs628 Ω → T.AuxNs4634 Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : AuxNs393 ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      aux_sym_8482 := (0, -S.diag)
      fld_401 := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [aux_sym_1429, R, mulVec, dotProduct])⟩
      fld_43 := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (aux_sym_1429 l).2 i + (R *ᵥ (aux_sym_1429 l).1) i = _
        simp [aux_sym_1429, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [auxDef_850, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, matrixComplexDef_131 (Ω + S.map (↑)) (T.map a) = matrixComplexDef_131 Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ complexDef_592 a.1 + complexDef_592
      (a.2 - R *ᵥ a.1) = Ω *ᵥ complexDef_592 a.1 + complexDef_592 a.2
    rw [sub_eq_add_neg, aux_eq_lem_15005, aux_eq_lem_3020, eq_of_matrix_lem_869, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : matrixComplexDef_131 (Ω + S.map (↑)) (aux_decl_185 2 T.aux_sym_8482) = -d := by
    funext i
    simp [matrixComplexDef_131, aux_decl_185, T, aux_sym_1429, complexDef_592, d, mulVec, dotProduct,
      div_eq_inv_mul]
  have h2 : (T.map a + aux_decl_185 2 T.aux_sym_8482).1 = a.1 := by
    funext i
    simp [aux_decl_185, T, aux_sym_1429]
  have h3 : ((auxDef_850 (aux_decl_185 2 T.aux_sym_8482) (T.map a) : ℝ) : ℂ) = complexDef_592 a.1 ⬝ᵥ d := by
    simp [auxDef_850, aux_decl_185, T, aux_sym_1429, complexDef_592, d, dotProduct, div_eq_inv_mul,
      mul_comm]
  have h4 : matrixComplexSumDef_18 (Ω + S.map (↑)) (matrixComplexDef_131 Ω a + -d) = matrixComplexSumDef_18 Ω
    (matrixComplexDef_131 Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := of_matrix_lem_77 hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i =>
      (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have aux_sym_10106 : 2 • d = fun i => (S i i : ℂ) :=
        funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [aux_sym_10106]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (complexExpDef_7 (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← aux_eq_lem_8318 k, ← eq_of_complex_lem_1045, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, aux_decl_655, matrixComplexDef_110, matrixComplexDef_110, aux_eq_lem_8354, hper, h1, h2, h3, h4,
    ← mul_assoc, ← eq_of_complex_lem_1045]
  congr 2
  simp

theorem matrix_complex_exists_of_det_lem {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : AuxNs393 ν, ∀ Ω : Matrix ν ν ℂ, AuxNs628 Ω →
      T.AuxNs4634 Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := aux_lem_92 hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := aux_eq_lem_15961 h1
  have h4 : R' * R = 1 := aux_eq_lem_15961 h2
  let T : AuxNs393 ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      aux_sym_8482 := 0
      fld_401 := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2),
        Prod.ext (aux_sym_6487 U' l.1).symm (aux_sym_6487 Uᵀ l.2).symm⟩
      fld_43 := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2),
        Prod.ext (aux_sym_6487 U l.1).symm (aux_sym_6487 U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, auxDef_850, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, matrixComplexDef_131 ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) =
    (U.map (↑))ᵀ *ᵥ matrixComplexDef_131 Ω a := fun a => by
    change _ *ᵥ complexDef_592 (R' *ᵥ a.1) + complexDef_592 (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [eq_of_matrix_lem_869, eq_of_matrix_lem_869, mulVec_mulVec, Matrix.mul_assoc, aux_eq_lem_15961 h1,
      Matrix.mul_one, matrixComplexDef_131, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : aux_decl_185 2 T.aux_sym_8482 = 0 := by
      ext i <;> simp [aux_decl_185, T, aux_sym_1429]
    have aux_sym_10106 : complexDef_592 (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ matrixComplexDef_131 Ω a = complexDef_592 a.1 ⬝ᵥ
      matrixComplexDef_131 Ω a := by
      change complexDef_592 (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [eq_of_matrix_lem_869, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, aux_eq_lem_15961 h1,
        one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : matrixComplexSumDef_18 ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ matrixComplexDef_131 Ω a) =
      matrixComplexSumDef_18 Ω (matrixComplexDef_131 Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = complexExpDef_7 ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [aux_sym_6487, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
        dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, aux_decl_655, h5, add_zero, matrixComplexDef_110, matrixComplexDef_110, hper, aux_sym_10106, h7]
    simp [auxDef_850, aux_eq_lem_15405]

end AuxNs4304

end
