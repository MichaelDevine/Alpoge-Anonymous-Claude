import Proofs.NumberField.NumberFieldMatrixTrace

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E E' a b c : Matrix κ κ ℤ} {k n : ℕ}

theorem AuxNs1836.aux_sym_148 {x y : ℤ} (h : (x : AuxNs1836) ∣ y) : x ∣ y := by
  have key : ∀ N : ℕ+, (N : ℤ) ∣ x → (N : ℤ) ∣ y := fun N hN => by
    obtain ⟨z, hz⟩ := h
    have e : ((y : ℤ) : ZMod N) = ((x : ℤ) : ZMod N) * z N := by simpa using congrFun hz N
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd x N).2 hN, zero_mul] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd y N).1 e
  rcases eq_or_ne x 0 with rfl | x₀
  · have e := key ⟨y.natAbs + 1, Nat.succ_pos _⟩ (dvd_zero _)
    rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by simp only [PNat.mk_coe, Int.natAbs_natCast]; omega)]
  · exact Int.natAbs_dvd.1 (key ⟨x.natAbs, Int.natAbs_pos.2 x₀⟩ (Int.natAbs_dvd.2 dvd_rfl))

omit [Fintype κ] [DecidableEq κ] in
theorem AuxNs1836.aux_lem_266 (h : a.map ((↑) : ℤ → AuxNs1836) = b.map (↑)) : a = b := by
  ext i l
  have e : ((a i l : ℤ) : AuxNs1836) = ((b i l : ℤ) : AuxNs1836) := congrFun (congrFun h i) l
  refine sub_eq_zero.1 (zero_dvd_iff.1 (AuxNs1836.aux_sym_148 ?_))
  rw [Int.cast_sub, e, sub_self]
  exact dvd_zero _

private abbrev matrixRingHomDef : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem eq_of_matrix_lem_491 (a : Matrix κ κ ℤ) : matrixRingHomDef aᵀ = (matrixRingHomDef a)ᵀ := rfl

private theorem aux_iff_lem_1932 : a ∈ matrixSubringComapDef j ↔ j * matrixRingHomDef a = matrixRingHomDef a * j := by
  simp only [matrixSubringComapDef, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

private theorem AuxNs1974.aux_eq_lem_113 (h : AuxNs1974 j E k) : jᵀ * matrixRingHomDef E = -(matrixRingHomDef E * j) := by
  have hpos : (jᵀ * matrixRingHomDef E).PosDef := h.positive
  have e := hpos.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← eq_of_matrix_lem_491, h.alternating,
    map_neg, neg_mul] at e
  exact e.symm

private theorem AuxNs1974.aux_lem_452 (h : AuxNs1974 j E k) : IsUnit (matrixRingHomDef E) := by
  have hpos : (jᵀ * matrixRingHomDef E).PosDef := h.positive
  have e := (isUnit_iff_isUnit_det _).1 hpos.isUnit
  rw [det_mul] at e
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right e)

open MatrixOrder in
private theorem trace_lt_of_matrix_lem_3 {P Q A : Matrix κ κ ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (A₀ : A ≠ 0) :
    0 < (Q * (Aᵀ * P * A)).trace := by
  obtain ⟨U, hU, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm]
  have M₀ : A * Uᵀ ≠ 0 := fun e => A₀ (((isUnit_transpose _).2 hU).mul_right_cancel (e.trans (zero_mul _).symm))
  have e : U * (Aᵀ * P * A) * Uᵀ = (A * Uᵀ)ᵀ * P * (A * Uᵀ) := by simp [Matrix.mul_assoc]
  rw [e]
  generalize A * Uᵀ = M at M₀
  have entry : ∀ i, (Mᵀ * P * M) i i = star (Mᵀ i) ⬝ᵥ P *ᵥ (Mᵀ i) := fun i => by
    rw [Matrix.mul_assoc]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, Mᵀ i ≠ 0 := by
    by_contra! hz
    exact M₀ (by ext l i; exact congrFun (hz i) l)
  exact Finset.sum_pos' (fun l _ => (hP.posSemidef.dotProduct_mulVec_nonneg _).trans_eq (entry l).symm)
    ⟨i, Finset.mem_univ _, (hP.dotProduct_mulVec_pos hi).trans_eq (entry i).symm⟩

theorem aux_iff_lem_891 : AuxNs246 j j a ↔ a ∈ matrixSubringComapDef j := by
  simp only [matrixSubringComapDef, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact eq_comm

theorem aux_mem_lem_291 (n₀ : n ≠ 0) (h : n • a ∈ matrixSubringComapDef j) : a ∈ matrixSubringComapDef j := by
  rw [aux_iff_lem_1932] at h ⊢
  rw [map_nsmul, mul_smul_comm, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact smul_right_injective _ (Nat.cast_ne_zero.2 n₀) h

theorem aux_eq_lem_11527 {M : Type} [AddCommGroup M] (B : M →+ M →+ ℤ) (symm : ∀ x y, B x y = B y x)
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
    have aux_sym_10818 := pos y y₀
    have e₁ := isometry x x
    have e₂ := nonneg (x + x + n • y)
    rw [hy] at e₁
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, symm y x] at e₁ e₂
    have small : B y y < B x x := by
      have e₃ : (n : ℤ) * (n * B y y) ≤ 4 * B x x := by linarith
      have e₄ : 9 * B y y ≤ n * (n * B y y) := by nlinarith [mul_le_mul hn' hn' (by norm_num) (by positivity)]
      linarith
    have e₅ := isometry x y
    rw [ih (B y y).toNat (by omega) y rfl, hy] at e₅
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at e₅
    nlinarith

theorem AuxNs1974.aux_mem_lem_538 (h : AuxNs1974 j E k) (h' : AuxNs1974 j E' n) (ha : a ∈ matrixSubringComapDef j)
    (hb : E * b = aᵀ * E') : b ∈ matrixSubringComapDef j := by
  rw [aux_iff_lem_1932] at ha ⊢
  have hb' : matrixRingHomDef E * matrixRingHomDef b = (matrixRingHomDef a)ᵀ * matrixRingHomDef E' := by rw [← map_mul, hb, map_mul, eq_of_matrix_lem_491]
  have hT : jᵀ * (matrixRingHomDef a)ᵀ = (matrixRingHomDef a)ᵀ * jᵀ := by rw [← transpose_mul, ← transpose_mul, ha]
  refine h.aux_lem_452.mul_left_cancel (neg_injective ?_)
  rw [← Matrix.mul_assoc, ← neg_mul, ← h.aux_eq_lem_113, Matrix.mul_assoc, hb', ← Matrix.mul_assoc (matrixRingHomDef E), hb',
    Matrix.mul_assoc, ← mul_neg, ← h'.aux_eq_lem_113, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]

theorem AuxNs1974.trace_eq_of_matrix_lem_25 (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1) (a b : Matrix κ κ ℤ) :
    (E' * aᵀ * E * b).trace = (E' * bᵀ * E * a).trace := by
  have alt : E'ᵀ = -E' := by
    have e : E * E'ᵀ = -(k • 1) := by
      have := congrArg transpose hE
      rw [transpose_mul, h.alternating, neg_mul, transpose_smul, transpose_one] at this
      rw [← this, neg_neg]
    have e' : k • E'ᵀ = k • -E' := by
      rw [← one_mul E'ᵀ, ← smul_mul_assoc, ← hE, Matrix.mul_assoc, e, mul_neg, mul_smul_comm, mul_one, smul_neg]
    ext i l
    exact smul_right_injective ℤ k₀ (congrFun (congrFun e' i) l)
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, h.alternating, alt]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem AuxNs1974.trace_lt_lem (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1) (ha : a ∈ matrixSubringComapDef j)
    (a₀ : a ≠ 0) : 0 < (E' * aᵀ * E * a).trace := by
  rw [aux_iff_lem_1932] at ha
  have hpos : (jᵀ * matrixRingHomDef E).PosDef := h.positive
  have hT : jᵀ * (matrixRingHomDef a)ᵀ = (matrixRingHomDef a)ᵀ * jᵀ := by rw [← transpose_mul, ← transpose_mul, ha]
  have hinv : matrixRingHomDef E' = (k : ℝ) • ((jᵀ * matrixRingHomDef E)⁻¹ * jᵀ) := by
    refine h.aux_lem_452.mul_right_cancel ?_
    rw [← map_mul, hE, map_nsmul, map_one, smul_mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hpos.isUnit), Nat.cast_smul_eq_nsmul]
  have e : (((E' * aᵀ * E * a).trace : ℤ) : ℝ) =
      k * ((jᵀ * matrixRingHomDef E)⁻¹ * ((matrixRingHomDef a)ᵀ * (jᵀ * matrixRingHomDef E) * matrixRingHomDef a)).trace := by
    have : (((E' * aᵀ * E * a).trace : ℤ) : ℝ) = (matrixRingHomDef (E' * aᵀ * E * a)).trace := by simp [matrixRingHomDef, trace]
    rw [this, map_mul, map_mul, map_mul, eq_of_matrix_lem_491, hinv, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      trace_smul, smul_eq_mul, Matrix.mul_assoc _ jᵀ, hT]
    simp only [Matrix.mul_assoc]
  have a₁ : matrixRingHomDef a ≠ 0 := fun h₀ => a₀ (map_injective Int.cast_injective (h₀.trans (map_zero matrixRingHomDef).symm))
  exact_mod_cast e ▸ mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero k₀)) (trace_lt_of_matrix_lem_3 hpos.inv hpos a₁)

theorem AuxNs1974.aux_eq_lem_43 (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hc : c ∈ matrixSubringComapDef j) (keep : cᵀ * E * c = E)
    (hn : 3 ≤ n) (trivial : c.map ((↑) : ℤ → ZMod n) = 1) : c = 1 := by
  obtain ⟨E', hE⟩ := h.exponent
  let B : matrixSubringComapDef j →+ matrixSubringComapDef j →+ ℤ := AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b => (E' * (a : Matrix κ κ ℤ)ᵀ * E * (b : Matrix κ κ ℤ)).trace) fun b b' => by
      rw [Subring.coe_add, mul_add, trace_add]) fun a a' => by
    ext b
    simp [transpose_add, mul_add, add_mul]
  have hB : ∀ a b, B a b = (E' * (a : Matrix κ κ ℤ)ᵀ * E * (b : Matrix κ κ ℤ)).trace := fun _ _ => rfl
  have hd : ∀ i l, ∃ d : ℤ, (c - 1) i l = n * d := fun i l => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_
    have e : ((c i l : ℤ) : ZMod n) = (1 : Matrix κ κ (ZMod n)) i l := congrFun (congrFun trivial i) l
    rw [Matrix.sub_apply, Int.cast_sub, e, one_apply, one_apply]
    split_ifs <;> simp
  choose d hd using hd
  have hd' : c - 1 = n • of d := by
    ext i l
    rw [hd, Matrix.smul_apply, of_apply, nsmul_eq_mul]
  have aux_sym_3558 : of d ∈ matrixSubringComapDef j := aux_mem_lem_291 (n := n) (by omega) (hd' ▸ sub_mem hc (one_mem _))
  have := aux_eq_lem_11527 B (fun x y => h.trace_eq_of_matrix_lem_25 k₀ hE _ _)
    (fun x x₀ => h.trace_lt_lem k₀ hE x.2 fun e => x₀ (Subtype.ext e)) (AddMonoidHom.mulLeft ⟨c, hc⟩) (fun x y => ?_) hn
    (fun x => ⟨⟨_, aux_sym_3558⟩ * x, Subtype.ext ?_⟩) 1
  · simpa using congrArg Subtype.val this
  · rw [hB, hB]
    conv_rhs => rw [← keep]
    simp [Matrix.mul_assoc]
  · change c * x = x + n • (of d * x)
    rw [← smul_mul_assoc, ← hd', sub_mul, one_mul, add_sub_cancel]

end AuxNs4304
