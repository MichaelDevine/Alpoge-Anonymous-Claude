import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726Part2

namespace CoreArithmeticNs2522

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E E' a b c : Matrix κ κ ℤ}
    {k n : ℕ}

theorem MatrixLinearNs726.discr_finrank_dvd_lem {x y : ℤ} (h : (x : MatrixLinearNs726) ∣ y) : x ∣ y := by
  have key : ∀ N : ℕ+, (N : ℤ) ∣ x → (N : ℤ) ∣ y := fun N hN => by
    obtain ⟨z, hz⟩ := h
    have e : ((y : ℤ) : ZMod N) = ((x : ℤ) : ZMod N) * z N := by simpa using congrFun hz N
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd x N).2 hN, zero_mul] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd y N).1 e
  rcases eq_or_ne x 0 with rfl | x₀
  · have e := key ⟨y.natAbs + 1, Nat.succ_pos _⟩ (dvd_zero _)
    rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by
      simp only [PNat.mk_coe, Int.natAbs_natCast]; omega)]
  · exact Int.natAbs_dvd.1 (key ⟨x.natAbs, Int.natAbs_pos.2 x₀⟩ (Int.natAbs_dvd.2 dvd_rfl))

omit [Fintype κ] [DecidableEq κ] in
theorem MatrixLinearNs726.matrix_linear_eq_lem_104 (h : a.map ((↑) : ℤ → MatrixLinearNs726) = b.map (↑)) : a = b := by
  ext i l
  have e : ((a i l : ℤ) : MatrixLinearNs726) = ((b i l : ℤ) : MatrixLinearNs726) := congrFun (congrFun h i) l
  refine sub_eq_zero.1 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem ?_))
  rw [Int.cast_sub, e, sub_self]
  exact dvd_zero _

private abbrev matrixDef_18 : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem matrix_linear_iff_of_matrix_lem_36 (a : Matrix κ κ ℤ) : matrixDef_18 aᵀ = (matrixDef_18 a)ᵀ := rfl

private theorem matrix_linear_iff_lem_1182 : a ∈ matrixMatrixDef_220 j ↔ j * matrixDef_18 a = matrixDef_18 a * j := by
  simp only [matrixMatrixDef_220, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]

private theorem MatrixLinearNs780.matrix_linear_eq_lem_86 (h : MatrixLinearNs780 j E k) :
    jᵀ * matrixDef_18 E = -(matrixDef_18 E * j) := by
  have hpos : (jᵀ * matrixDef_18 E).PosDef := h.positive
  have e := hpos.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← matrix_linear_iff_of_matrix_lem_36,
    h.alternating,
    map_neg, neg_mul] at e
  exact e.symm

private theorem MatrixLinearNs780.matrix_linear_eq_lem_176 (h : MatrixLinearNs780 j E k) : IsUnit (matrixDef_18 E) := by
  have hpos : (jᵀ * matrixDef_18 E).PosDef := h.positive
  have e := (isUnit_iff_isUnit_det _).1 hpos.isUnit
  rw [det_mul] at e
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right e)

open MatrixOrder in
private theorem matrix_linear_lt_of_matrix_lem_8 {P Q A : Matrix κ κ ℝ} (hQ : Q.PosDef) (hP : P.PosDef)
    (A₀ : A ≠ 0) :
    0 < (Q * (Aᵀ * P * A)).trace := by
  obtain ⟨U, hU, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
    trace_mul_comm]
  have M₀ : A * Uᵀ ≠ 0 :=
    fun e => A₀ (((isUnit_transpose _).2 hU).mul_right_cancel (e.trans (zero_mul _).symm))
  have e : U * (Aᵀ * P * A) * Uᵀ = (A * Uᵀ)ᵀ * P * (A * Uᵀ) := by simp [Matrix.mul_assoc]
  rw [e]
  generalize A * Uᵀ = M at M₀
  have entry : ∀ i, (Mᵀ * P * M) i i = star (Mᵀ i) ⬝ᵥ P *ᵥ (Mᵀ i) := fun i => by
    rw [Matrix.mul_assoc]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, Mᵀ i ≠ 0 := by
    by_contra! hz
    exact M₀ (by ext l i; exact congrFun (hz i) l)
  exact Finset.sum_pos' (fun l _ => (hP.posSemidef.dotProduct_mulVec_nonneg _).trans_eq
    (entry l).symm)
    ⟨i, Finset.mem_univ _, (hP.dotProduct_mulVec_pos hi).trans_eq (entry i).symm⟩

theorem matrix_linear_iff_lem_530 : CombinatoricsGraphNs14 j j a ↔ a ∈ matrixMatrixDef_220 j := by
  simp only [matrixMatrixDef_220, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  exact eq_comm

theorem matrix_linear_exists_lem_160 (n₀ : n ≠ 0) (h : n • a ∈ matrixMatrixDef_220 j) : a ∈ matrixMatrixDef_220 j := by
  rw [matrix_linear_iff_lem_1182] at h ⊢
  rw [map_nsmul, mul_smul_comm, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact smul_right_injective _ (Nat.cast_ne_zero.2 n₀) h

theorem matrix_linear_eq_lem_9790 {M : Type} [AddCommGroup M] (B : M →+ M →+ ℤ) (symm : ∀ x y,
    B x y = B y x)
    (pos : ∀ x ≠ 0, 0 < B x x) (T : M →+ M) (isometry : ∀ x y, B (T x) (T y) = B x y) (hn : 3 ≤ n)
    (trivial : ∀ x, ∃ y, T x = x + n • y) (x : M) : T x = x := by
  have nonneg : ∀ x, 0 ≤ B x x := fun x => by
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    · exact (pos x x₀).le
  induction hm : (B x x).toNat using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    obtain ⟨y, hy⟩ := trivial x
    rcases eq_or_ne y 0 with rfl | y₀
    · simpa using hy
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := pos y y₀
    have e₁ := isometry x x
    have e₂ := nonneg (x + x + n • y)
    rw [hy] at e₁
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
      symm y x] at e₁ e₂
    have small : B y y < B x x := by
      have e₃ : (n : ℤ) * (n * B y y) ≤ 4 * B x x := by linarith
      have e₄ : 9 * B y y ≤ n * (n * B y y) := by
        nlinarith [mul_le_mul hn' hn' (by norm_num) (by positivity)]
      linarith
    have e₅ := isometry x y
    rw [ih (B y y).toNat (by omega) y rfl, hy] at e₅
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
      nsmul_eq_mul] at e₅
    nlinarith

theorem MatrixLinearNs780.matrix_linear_mem_lem_506 (h : MatrixLinearNs780 j E k) (h' : MatrixLinearNs780 j E' n)
    (ha : a ∈ matrixMatrixDef_220 j)
    (hb : E * b = aᵀ * E') : b ∈ matrixMatrixDef_220 j := by
  rw [matrix_linear_iff_lem_1182] at ha ⊢
  have hb' : matrixDef_18 E * matrixDef_18 b = (matrixDef_18 a)ᵀ * matrixDef_18 E' := by
    rw [← map_mul, hb, map_mul, matrix_linear_iff_of_matrix_lem_36]
  have hT : jᵀ * (matrixDef_18 a)ᵀ = (matrixDef_18 a)ᵀ * jᵀ := by rw [← transpose_mul, ← transpose_mul, ha]
  refine h.matrix_linear_eq_lem_176.mul_left_cancel (neg_injective ?_)
  rw [← Matrix.mul_assoc, ← neg_mul, ← h.matrix_linear_eq_lem_86, Matrix.mul_assoc, hb',
    ← Matrix.mul_assoc (matrixDef_18 E), hb',
    Matrix.mul_assoc, ← mul_neg, ← h'.matrix_linear_eq_lem_86, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]

theorem MatrixLinearNs780.matrix_linear_eq_of_matrix_lem_1418 (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1)
    (a b : Matrix κ κ ℤ) :
    (E' * aᵀ * E * b).trace = (E' * bᵀ * E * a).trace := by
  have alt : E'ᵀ = -E' := by
    have e : E * E'ᵀ = -(k • 1) := by
      have := congrArg transpose hE
      rw [transpose_mul, h.alternating, neg_mul, transpose_smul, transpose_one] at this
      rw [← this, neg_neg]
    have e' : k • E'ᵀ = k • -E' := by
      rw [← one_mul E'ᵀ, ← smul_mul_assoc, ← hE, Matrix.mul_assoc, e, mul_neg, mul_smul_comm,
        mul_one, smul_neg]
    ext i l
    exact smul_right_injective ℤ k₀ (congrFun (congrFun e' i) l)
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    h.alternating, alt]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem MatrixLinearNs780.matrix_linear_lt_lem_6 (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1)
    (ha : a ∈ matrixMatrixDef_220 j)
    (a₀ : a ≠ 0) : 0 < (E' * aᵀ * E * a).trace := by
  rw [matrix_linear_iff_lem_1182] at ha
  have hpos : (jᵀ * matrixDef_18 E).PosDef := h.positive
  have hT : jᵀ * (matrixDef_18 a)ᵀ = (matrixDef_18 a)ᵀ * jᵀ := by rw [← transpose_mul, ← transpose_mul, ha]
  have hinv : matrixDef_18 E' = (k : ℝ) • ((jᵀ * matrixDef_18 E)⁻¹ * jᵀ) := by
    refine h.matrix_linear_eq_lem_176.mul_right_cancel ?_
    rw [← map_mul, hE, map_nsmul, map_one, smul_mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hpos.isUnit), Nat.cast_smul_eq_nsmul]
  have e : (((E' * aᵀ * E * a).trace : ℤ) : ℝ) =
      k * ((jᵀ * matrixDef_18 E)⁻¹ * ((matrixDef_18 a)ᵀ * (jᵀ * matrixDef_18 E) * matrixDef_18 a)).trace := by
    have : (((E' * aᵀ * E * a).trace : ℤ) : ℝ) = (matrixDef_18 (E' * aᵀ * E * a)).trace := by
      simp [matrixDef_18, trace]
    rw [this, map_mul, map_mul, map_mul, matrix_linear_iff_of_matrix_lem_36, hinv, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc,
      trace_smul, smul_eq_mul, Matrix.mul_assoc _ jᵀ, hT]
    simp only [Matrix.mul_assoc]
  have a₁ : matrixDef_18 a ≠ 0 :=
    fun h₀ => a₀ (map_injective Int.cast_injective (h₀.trans (map_zero matrixDef_18).symm))
  exact_mod_cast e ▸ mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero k₀))
    (matrix_linear_lt_of_matrix_lem_8 hpos.inv hpos a₁)

theorem MatrixLinearNs780.schemes_curves_eq_of_matrix_lem (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0) (hc : c ∈ matrixMatrixDef_220 j)
    (keep : cᵀ * E * c = E)
    (hn : 3 ≤ n) (trivial : c.map ((↑) : ℤ → ZMod n) = 1) : c = 1 := by
  obtain ⟨E', hE⟩ := h.exponent
  let B : matrixMatrixDef_220 j →+ matrixMatrixDef_220 j →+ ℤ := AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b => (E' * (a : Matrix κ κ ℤ)ᵀ * E * (b : Matrix κ κ ℤ)).trace) fun b b' => by
      rw [Subring.coe_add, mul_add, trace_add]) fun a a' => by
    ext b
    simp [transpose_add, mul_add, add_mul]
  have hB : ∀ a b, B a b = (E' * (a : Matrix κ κ ℤ)ᵀ * E * (b : Matrix κ κ ℤ)).trace :=
    fun _ _ => rfl
  have hd : ∀ i l, ∃ d : ℤ, (c - 1) i l = n * d := fun i l => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_
    have e : ((c i l : ℤ) : ZMod n) = (1 : Matrix κ κ (ZMod n)) i l :=
      congrFun (congrFun trivial i) l
    rw [Matrix.sub_apply, Int.cast_sub, e, one_apply, one_apply]
    split_ifs <;> simp
  choose d hd using hd
  have hd' : c - 1 = n • of d := by
    ext i l
    rw [hd, Matrix.smul_apply, of_apply, nsmul_eq_mul]
  have matrixLinearDef_510 : of d ∈ matrixMatrixDef_220 j :=
    matrix_linear_exists_lem_160 (n := n) (by omega) (hd' ▸ sub_mem hc (one_mem _))
  have := matrix_linear_eq_lem_9790 B (fun x y => h.matrix_linear_eq_of_matrix_lem_1418 k₀ hE _ _)
    (fun x x₀ => h.matrix_linear_lt_lem_6 k₀ hE x.2 fun e => x₀ (Subtype.ext e)) (AddMonoidHom.mulLeft ⟨c,
      hc⟩) (fun x y => ?_) hn
    (fun x => ⟨⟨_, matrixLinearDef_510⟩ * x, Subtype.ext ?_⟩) 1
  · simpa using congrArg Subtype.val this
  · rw [hB, hB]
    conv_rhs => rw [← keep]
    simp [Matrix.mul_assoc]
  · change c * x = x + n • (of d * x)
    rw [← smul_mul_assoc, ← hd', sub_mul, one_mul, add_sub_cancel]

end CoreArithmeticNs2522

namespace CoreArithmeticNs2522

open Matrix

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ} {E E' : Matrix κ κ ℤ}
    {k n : ℕ}
  (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726)

def matrixDef_242 (s : G) : Matrix κ κ MatrixLinearNs726 →+ Matrix κ κ MatrixLinearNs726 :=
  .mk' (fun X => χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹)) fun X Y => by rw [mul_add, add_mul, smul_add]

private theorem matrix_eq_lem_438 (s : G) (X : Matrix κ κ MatrixLinearNs726) :
    matrixDef_242 ρ χ s X = χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹) := rfl

theorem matrix_linear_eq_of_matrix_lem_1184 (s u : G) (X : Matrix κ κ MatrixLinearNs726) :
    matrixDef_242 ρ χ (s * u) X = matrixDef_242 ρ χ s (matrixDef_242 ρ χ u X) := by
  simp only [matrix_eq_lem_438, _root_.mul_inv_rev, map_mul, transpose_mul, mul_smul, Matrix.mul_smul,
    Matrix.smul_mul,
    mul_assoc]

theorem matrix_linear_eq_of_matrix_lem_888 (s : G) (X Y : Matrix κ κ MatrixLinearNs726) :
    matrixDef_242 ρ χ s (X * Y) = matrixDef_242 ρ χ s X * (ρ s * Y * ρ s⁻¹) := by
  simp only [matrix_eq_lem_438, Matrix.smul_mul, mul_assoc]
  rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem matrix_linear_eq_of_matrix_lem_834 (s : G) (X Y : Matrix κ κ MatrixLinearNs726) :
    matrixDef_242 ρ χ s (Yᵀ * X) = (ρ s * Y * ρ s⁻¹)ᵀ * matrixDef_242 ρ χ s X := by
  simp only [matrix_eq_lem_438, Matrix.mul_smul, transpose_mul, mul_assoc]
  rw [← mul_assoc (ρ s)ᵀ, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one,
    one_mul]

variable {ρ χ}

theorem matrix_linear_iff_lem_462 {s : G} :
    MatrixLinearNs1224 (ρ s) (χ s) E E' ↔ E'.map (↑) = matrixDef_242 ρ χ s (E.map (↑)) := by
  have cancel (a b : G) (h : a * b = 1) (X) : (ρ b)ᵀ * ((ρ a)ᵀ * X * ρ a) * ρ b = X := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← map_mul, h, map_one, transpose_one,
      one_mul, mul_one]
  rw [MatrixLinearNs1224, matrix_eq_lem_438, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact ⟨fun h => by
    rw [← h, cancel _ _ (mul_inv_cancel s)], fun h => by rw [h, cancel _ _ (inv_mul_cancel s)]⟩

omit [DecidableEq κ] in
theorem matrix_linear_eq_of_matrix_lem_366 (X Y : Matrix κ κ ℤ) :
    (X * Y).map ((↑) : ℤ → MatrixLinearNs726) = X.map ((↑) : ℤ → MatrixLinearNs726) * Y.map ((↑) : ℤ → MatrixLinearNs726) :=
  Matrix.map_mul (f := Int.castRingHom MatrixLinearNs726)

theorem matrix_eq_lem_1300 (h : ∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧
    MatrixLinearNs944 (ρ s) (ρ s) a a') :
    ∃ α : G →* RingAut (matrixMatrixDef_220 j), ∀ s a, (α s a : Matrix κ κ ℤ).map (↑) =
      ρ s * (a : Matrix κ κ ℤ).map (↑) * ρ s⁻¹ := by
  let c : matrixMatrixDef_220 j →+* Matrix κ κ MatrixLinearNs726 :=
    (Int.castRingHom MatrixLinearNs726).mapMatrix.comp (matrixMatrixDef_220 j).subtype
  have inj : Function.Injective c := fun a b e => Subtype.ext (MatrixLinearNs726.matrix_linear_eq_lem_104 e)
  have : ∀ s a, ∃ a', c a' = ρ s * c a * ρ s⁻¹ := fun s a => by
    obtain ⟨a', l, e⟩ := h s a (matrix_linear_iff_lem_530.2 a.2)
    refine ⟨⟨a', matrix_linear_iff_lem_530.1 l⟩, ?_⟩
    rw [show ρ s * c a = c ⟨a', matrix_linear_iff_lem_530.1 l⟩ * ρ s from e, mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  choose f hf using this
  let _ : MulSemiringAction G (matrixMatrixDef_220 j) :=
    { smul := f
      one_smul a := inj ((hf 1 a).trans (by simp))
      mul_smul s u a := inj (show c (f _ _) = c (f s (f u a)) by simp [hf, mul_assoc])
      smul_zero s := inj ((hf s 0).trans (by simp))
      smul_add s a b := inj (show c (f _ _) = c (f s a + f s b) by simp [hf, mul_add, add_mul])
      smul_one s := inj ((hf s 1).trans (by simp [← map_mul]))
      smul_mul s a b := inj (show c (f _ _) = c (f s a * f s b) by
        simp only [hf, map_mul, mul_assoc]
        rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]) }
  exact ⟨MulSemiringAction.toRingAut G _, hf⟩

theorem det_ne_zero_lem_70 (h : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : E.det ≠ 0 := fun e => by
  have := h.det_pos
  rw [det_mul, ← Int.cast_det, e] at this
  simp at this

theorem MatrixLinearNs780.artin_galois_eq_lem_36 (h : MatrixLinearNs780 j E k) {s : G} (alt : E'ᵀ = -E')
    (pos : (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef) (e : MatrixLinearNs1224 (ρ s) (χ s) E E') :
      MatrixLinearNs780 j E' k := by
  obtain ⟨D, hD⟩ := h.exponent
  let c := (Int.castRingHom MatrixLinearNs726).mapMatrix (m := κ)
  have inv : χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) * c E' = k • 1 := by
    rw [← mul_one (c E'), ← map_one ρ, ← mul_inv_cancel s, map_mul, Matrix.smul_mul, mul_assoc,
      ← mul_assoc (c E'),
      ← mul_assoc (ρ s)ᵀ, ← mul_assoc (ρ s)ᵀ, show (ρ s)ᵀ * c E' * ρ s = χ s • c E from e,
        Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, mul_assoc,
        ← mul_assoc (c D), ← map_mul,
      hD, map_nsmul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  generalize χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) = X at inv
  have adj : c (k • E'.adjugate) = E'.det • X := by
    rw [map_nsmul, ← one_mul (c _), ← smul_mul_assoc, ← inv, mul_assoc, ← map_mul, mul_adjugate,
      map_zsmul, map_one,
      mul_smul_comm, mul_one]
  choose Y hY using fun a b => MatrixLinearNs726.discr_finrank_dvd_lem (x := E'.det) (y := (k • E'.adjugate) a b)
    ⟨X a b, (congrFun₂ adj a b).trans (zsmul_eq_mul _ _)⟩
  refine ⟨alt, pos, of Y, smul_right_injective _ (det_ne_zero_lem_70 pos) ?_⟩
  dsimp only
  rw [← smul_mul_assoc, show E'.det • of Y = k • E'.adjugate from (Matrix.ext hY).symm,
    smul_mul_assoc, adjugate_mul,
    smul_comm]

theorem MatrixLinearNs780.polynomial_rings_eq_lem_88 (h : MatrixLinearNs780 j E k) (d : k ∣ n) : MatrixLinearNs780 j E n := by
  obtain ⟨D, hD⟩ := h.exponent
  obtain ⟨m, rfl⟩ := d
  exact ⟨h.1, h.2, m • D, by rw [smul_mul_assoc, hD, smul_smul, mul_comm]⟩

theorem CoreArithmeticNs522.polynomial_rings_eq_lem_88 (h : CoreArithmeticNs522 j k) (d : k ∣ n) : CoreArithmeticNs522 j n := fun φ => by
  obtain ⟨m, rfl⟩ := d
  exact (h (m • φ)).imp fun b e a => (e a).trans (by simp [mul_assoc])

theorem MatrixLinearNs780.matrix_linear_eq_of_matrix_zmod_lem_28 (h : MatrixLinearNs780 j E k) (k₀ : k ≠ 0)
    {α : RingAut (matrixMatrixDef_220 j)}
    (trace : ∀ a, (α a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (adjoint : ∀ a b : matrixMatrixDef_220 j, E * b = (a : Matrix κ κ ℤ)ᵀ * E →
      E * α b = (α a : Matrix κ κ ℤ)ᵀ * E)
    (trivial : ∀ a : matrixMatrixDef_220 j, (a : Matrix κ κ ℤ).map ((↑) : ℤ →
      ZMod 16) = (α a : Matrix κ κ ℤ).map (↑)) :
    α = 1 := by
  obtain ⟨D, hD⟩ := h.exponent
  have hD' : E * D = k • 1 := smul_right_injective _ (det_ne_zero_lem_70 h.positive) (by
    dsimp only
    rw [← mul_one (E * D), ← mul_smul_comm, smul_comm, ← mul_adjugate, mul_assoc, ← mul_assoc D, hD,
      smul_mul_assoc,
      one_mul, mul_smul_comm])
  refine RingEquiv.ext (matrix_linear_eq_lem_9790 (n := 16) (M := matrixMatrixDef_220 j)
    (.mk' (fun a => .mk' (fun b => (D * (a : Matrix κ κ ℤ)ᵀ * E * b).trace) fun b c => by
      simp [mul_add])
      fun a b => by ext; simp [mul_add, add_mul]) (fun a b => h.matrix_linear_eq_of_matrix_lem_1418 k₀ hD _ _)
    (fun a a₀ => h.matrix_linear_lt_lem_6 k₀ hD a.2 fun e => a₀ (Subtype.ext e)) α.toAddMonoidHom (fun a b =>
      ?_) (by decide)
    fun a => ?_)
  · have e : E * (D * (a : Matrix κ κ ℤ)ᵀ * E) = ((k • a : matrixMatrixDef_220 j) : Matrix κ κ ℤ)ᵀ * E := by
      rw [← mul_assoc, ← mul_assoc, hD', smul_mul_assoc, one_mul, AddSubgroupClass.coe_nsmul,
        transpose_smul]
    have q := congrArg (D * ·) (adjoint _ ⟨_, h.matrix_linear_mem_lem_506 h (k • a).2 e⟩ e)
    rw [← mul_assoc, hD, smul_mul_assoc, one_mul, map_nsmul, AddSubgroupClass.coe_nsmul (α a),
      transpose_smul,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc] at q
    have := trace (⟨_, h.matrix_linear_mem_lem_506 h (k • a).2 e⟩ * b)
    rwa [map_mul, Subring.coe_mul, show (α _).1 = _ from Matrix.ext fun x y =>
      nsmul_right_injective k₀ (congrFun₂ q x y)] at this
  · choose Y hY using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub (a.1 x y) ((α a).1 x y) 16).1
      (congrFun₂ (trivial a) x y)
    have e : (16 : ℕ) • of Y = (α a - a : matrixMatrixDef_220 j) :=
      Matrix.ext fun x y => (nsmul_eq_mul _ _).trans (hY x y).symm
    exact ⟨⟨of Y, matrix_linear_exists_lem_160 (n := 16) (by decide) (e ▸ (α a - a).2)⟩,
      eq_add_of_sub_eq' (Subtype.ext e.symm)⟩

theorem matrix_linear_eq_lem_11576 (h : IsMatrixComputableCardExistsPred4) : IsMatrixComputableCardExistsPred := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun t => H (t + (16 ^ t) ^ t * 16), by
    fun_prop, fun κ G _ _ _ j ρ χ E t hκ dual matrix_linear_eq_of_mvpoly_poly_lem_274 ⟨conj, keep⟩ lin => ?_⟩
  obtain ⟨α, hα⟩ := matrix_eq_lem_1300 lin
  choose F alt pos conj using conj
  have hF s := matrix_linear_iff_lem_462.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : MatrixLinearNs726) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : matrixMatrixDef_220 j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hα, hF, hF, matrix_linear_eq_of_matrix_lem_1184,
      matrix_linear_eq_of_matrix_lem_1184, ← hF, ← hF,
      ← matrix_linear_eq_of_matrix_lem_888, ← matrix_linear_eq_of_matrix_lem_834, ← transpose_map, ← matrix_linear_eq_of_matrix_lem_366,
        ← matrix_linear_eq_of_matrix_lem_366, e])
  let π : MatrixLinearNs726 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [hF, hF, matrix_linear_eq_of_matrix_lem_1184, ← matrix_linear_iff_lem_462.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (matrix_linear_eq_of_mvpoly_poly_lem_274.artin_galois_eq_lem_36 (alt 1) (pos 1) (conj 1)).matrix_linear_eq_of_matrix_zmod_lem_28 t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.polynomial_rings_eq_lem_88 d)
    (by rintro ⟨s⟩; exact (matrix_linear_eq_of_mvpoly_poly_lem_274.artin_galois_eq_lem_36 (alt s) (pos s) (conj s)).polynomial_rings_eq_lem_88 d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => matrix_linear_iff_lem_462.2 ?_⟩
  change (Int.castRingHom MatrixLinearNs726).mapMatrix _ = matrixDef_242 ρ χ γ
    ((Int.castRingHom MatrixLinearNs726).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → MatrixLinearNs726) =
      matrixDef_242 ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hF, matrix_linear_eq_of_matrix_lem_888,
      matrix_linear_eq_of_matrix_lem_834]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (matrix_linear_eq_of_matrix_lem_1184 ρ χ γ s _).symm).trans (term (γ * s)).symm

end CoreArithmeticNs2522
