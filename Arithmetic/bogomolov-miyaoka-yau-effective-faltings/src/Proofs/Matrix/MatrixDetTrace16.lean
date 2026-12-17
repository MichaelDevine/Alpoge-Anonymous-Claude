import Proofs.NumberField.NumberFieldMatrixDet25

namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E E' a b c : Matrix κ κ ℤ}
    {k n : ℕ}

theorem AuxNs1836.aux_sym_148 {x y : ℤ} (h : (x : AuxNs1836) ∣ y) : x ∣ y := by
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
theorem AuxNs1836.aux_lem_266 (h : a.map ((↑) : ℤ → AuxNs1836) = b.map (↑)) : a = b := by
  ext i l
  have e : ((a i l : ℤ) : AuxNs1836) = ((b i l : ℤ) : AuxNs1836) := congrFun (congrFun h i) l
  refine sub_eq_zero.1 (zero_dvd_iff.1 (AuxNs1836.aux_sym_148 ?_))
  rw [Int.cast_sub, e, sub_self]
  exact dvd_zero _

private abbrev matrixRingHomDef : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem eq_of_matrix_lem_491 (a : Matrix κ κ ℤ) : matrixRingHomDef aᵀ = (matrixRingHomDef a)ᵀ := rfl

private theorem aux_iff_lem_1932 : a ∈ matrixSubringComapDef j ↔ j * matrixRingHomDef a = matrixRingHomDef a * j := by
  simp only [matrixSubringComapDef, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]

private theorem AuxNs1974.aux_eq_lem_113 (h : AuxNs1974 j E k) :
    jᵀ * matrixRingHomDef E = -(matrixRingHomDef E * j) := by
  have hpos : (jᵀ * matrixRingHomDef E).PosDef := h.positive
  have e := hpos.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← eq_of_matrix_lem_491,
    h.alternating,
    map_neg, neg_mul] at e
  exact e.symm

private theorem AuxNs1974.aux_lem_452 (h : AuxNs1974 j E k) : IsUnit (matrixRingHomDef E) := by
  have hpos : (jᵀ * matrixRingHomDef E).PosDef := h.positive
  have e := (isUnit_iff_isUnit_det _).1 hpos.isUnit
  rw [det_mul] at e
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right e)

open MatrixOrder in
private theorem trace_lt_of_matrix_lem_3 {P Q A : Matrix κ κ ℝ} (hQ : Q.PosDef) (hP : P.PosDef)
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

theorem aux_iff_lem_891 : AuxNs246 j j a ↔ a ∈ matrixSubringComapDef j := by
  simp only [matrixSubringComapDef, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  exact eq_comm

theorem aux_mem_lem_291 (n₀ : n ≠ 0) (h : n • a ∈ matrixSubringComapDef j) : a ∈ matrixSubringComapDef j := by
  rw [aux_iff_lem_1932] at h ⊢
  rw [map_nsmul, mul_smul_comm, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact smul_right_injective _ (Nat.cast_ne_zero.2 n₀) h

theorem aux_eq_lem_11527 {M : Type} [AddCommGroup M] (B : M →+ M →+ ℤ) (symm : ∀ x y,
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
    have aux_sym_10818 := pos y y₀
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

theorem AuxNs1974.aux_mem_lem_538 (h : AuxNs1974 j E k) (h' : AuxNs1974 j E' n)
    (ha : a ∈ matrixSubringComapDef j)
    (hb : E * b = aᵀ * E') : b ∈ matrixSubringComapDef j := by
  rw [aux_iff_lem_1932] at ha ⊢
  have hb' : matrixRingHomDef E * matrixRingHomDef b = (matrixRingHomDef a)ᵀ * matrixRingHomDef E' := by
    rw [← map_mul, hb, map_mul, eq_of_matrix_lem_491]
  have hT : jᵀ * (matrixRingHomDef a)ᵀ = (matrixRingHomDef a)ᵀ * jᵀ := by rw [← transpose_mul, ← transpose_mul, ha]
  refine h.aux_lem_452.mul_left_cancel (neg_injective ?_)
  rw [← Matrix.mul_assoc, ← neg_mul, ← h.aux_eq_lem_113, Matrix.mul_assoc, hb',
    ← Matrix.mul_assoc (matrixRingHomDef E), hb',
    Matrix.mul_assoc, ← mul_neg, ← h'.aux_eq_lem_113, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]

theorem AuxNs1974.trace_eq_of_matrix_lem_25 (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1)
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

theorem AuxNs1974.trace_lt_lem (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hE : E' * E = k • 1)
    (ha : a ∈ matrixSubringComapDef j)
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
    have : (((E' * aᵀ * E * a).trace : ℤ) : ℝ) = (matrixRingHomDef (E' * aᵀ * E * a)).trace := by
      simp [matrixRingHomDef, trace]
    rw [this, map_mul, map_mul, map_mul, eq_of_matrix_lem_491, hinv, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc,
      trace_smul, smul_eq_mul, Matrix.mul_assoc _ jᵀ, hT]
    simp only [Matrix.mul_assoc]
  have a₁ : matrixRingHomDef a ≠ 0 :=
    fun h₀ => a₀ (map_injective Int.cast_injective (h₀.trans (map_zero matrixRingHomDef).symm))
  exact_mod_cast e ▸ mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero k₀))
    (trace_lt_of_matrix_lem_3 hpos.inv hpos a₁)

theorem AuxNs1974.aux_eq_lem_43 (h : AuxNs1974 j E k) (k₀ : k ≠ 0) (hc : c ∈ matrixSubringComapDef j)
    (keep : cᵀ * E * c = E)
    (hn : 3 ≤ n) (trivial : c.map ((↑) : ℤ → ZMod n) = 1) : c = 1 := by
  obtain ⟨E', hE⟩ := h.exponent
  let B : matrixSubringComapDef j →+ matrixSubringComapDef j →+ ℤ := AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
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
  have aux_sym_3558 : of d ∈ matrixSubringComapDef j :=
    aux_mem_lem_291 (n := n) (by omega) (hd' ▸ sub_mem hc (one_mem _))
  have := aux_eq_lem_11527 B (fun x y => h.trace_eq_of_matrix_lem_25 k₀ hE _ _)
    (fun x x₀ => h.trace_lt_lem k₀ hE x.2 fun e => x₀ (Subtype.ext e)) (AddMonoidHom.mulLeft ⟨c,
      hc⟩) (fun x y => ?_) hn
    (fun x => ⟨⟨_, aux_sym_3558⟩ * x, Subtype.ext ?_⟩) 1
  · simpa using congrArg Subtype.val this
  · rw [hB, hB]
    conv_rhs => rw [← keep]
    simp [Matrix.mul_assoc]
  · change c * x = x + n • (of d * x)
    rw [← smul_mul_assoc, ← hd', sub_mul, one_mul, add_sub_cancel]

end AuxNs4304

namespace AuxNs4304

open Matrix

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ} {E E' : Matrix κ κ ℤ}
    {k n : ℕ}
  (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836)

def matrixDef_86 (s : G) : Matrix κ κ AuxNs1836 →+ Matrix κ κ AuxNs1836 :=
  .mk' (fun X => χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹)) fun X Y => by rw [mul_add, add_mul, smul_add]

private theorem eq_of_matrix_lem_141 (s : G) (X : Matrix κ κ AuxNs1836) :
    matrixDef_86 ρ χ s X = χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹) := rfl

theorem eq_of_matrix_lem_780 (s u : G) (X : Matrix κ κ AuxNs1836) :
    matrixDef_86 ρ χ (s * u) X = matrixDef_86 ρ χ s (matrixDef_86 ρ χ u X) := by
  simp only [eq_of_matrix_lem_141, _root_.mul_inv_rev, map_mul, transpose_mul, mul_smul, Matrix.mul_smul,
    Matrix.smul_mul,
    mul_assoc]

theorem eq_of_matrix_lem_590 (s : G) (X Y : Matrix κ κ AuxNs1836) :
    matrixDef_86 ρ χ s (X * Y) = matrixDef_86 ρ χ s X * (ρ s * Y * ρ s⁻¹) := by
  simp only [eq_of_matrix_lem_141, Matrix.smul_mul, mul_assoc]
  rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem eq_of_matrix_lem_550 (s : G) (X Y : Matrix κ κ AuxNs1836) :
    matrixDef_86 ρ χ s (Yᵀ * X) = (ρ s * Y * ρ s⁻¹)ᵀ * matrixDef_86 ρ χ s X := by
  simp only [eq_of_matrix_lem_141, Matrix.mul_smul, transpose_mul, mul_assoc]
  rw [← mul_assoc (ρ s)ᵀ, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one,
    one_mul]

variable {ρ χ}

theorem aux_iff_lem_796 {s : G} :
    AuxNs3118 (ρ s) (χ s) E E' ↔ E'.map (↑) = matrixDef_86 ρ χ s (E.map (↑)) := by
  have cancel (a b : G) (h : a * b = 1) (X) : (ρ b)ᵀ * ((ρ a)ᵀ * X * ρ a) * ρ b = X := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← map_mul, h, map_one, transpose_one,
      one_mul, mul_one]
  rw [AuxNs3118, eq_of_matrix_lem_141, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact ⟨fun h => by
    rw [← h, cancel _ _ (mul_inv_cancel s)], fun h => by rw [h, cancel _ _ (inv_mul_cancel s)]⟩

omit [DecidableEq κ] in
theorem eq_of_matrix_lem_218 (X Y : Matrix κ κ ℤ) :
    (X * Y).map ((↑) : ℤ → AuxNs1836) = X.map ((↑) : ℤ → AuxNs1836) * Y.map ((↑) : ℤ → AuxNs1836) :=
  Matrix.map_mul (f := Int.castRingHom AuxNs1836)

theorem matrix_exists_lem_3 (h : ∀ s a, AuxNs246 j j a → ∃ a', AuxNs246 j j a' ∧
    AuxNs2408 (ρ s) (ρ s) a a') :
    ∃ α : G →* RingAut (matrixSubringComapDef j), ∀ s a, (α s a : Matrix κ κ ℤ).map (↑) =
      ρ s * (a : Matrix κ κ ℤ).map (↑) * ρ s⁻¹ := by
  let c : matrixSubringComapDef j →+* Matrix κ κ AuxNs1836 :=
    (Int.castRingHom AuxNs1836).mapMatrix.comp (matrixSubringComapDef j).subtype
  have inj : Function.Injective c := fun a b e => Subtype.ext (AuxNs1836.aux_lem_266 e)
  have : ∀ s a, ∃ a', c a' = ρ s * c a * ρ s⁻¹ := fun s a => by
    obtain ⟨a', l, e⟩ := h s a (aux_iff_lem_891.2 a.2)
    refine ⟨⟨a', aux_iff_lem_891.1 l⟩, ?_⟩
    rw [show ρ s * c a = c ⟨a', aux_iff_lem_891.1 l⟩ * ρ s from e, mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  choose f hf using this
  let _ : MulSemiringAction G (matrixSubringComapDef j) :=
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

theorem det_ne_zero_lem_22 (h : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : E.det ≠ 0 := fun e => by
  have := h.det_pos
  rw [det_mul, ← Int.cast_det, e] at this
  simp at this

theorem AuxNs1974.aux_sym_114 (h : AuxNs1974 j E k) {s : G} (alt : E'ᵀ = -E')
    (pos : (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef) (e : AuxNs3118 (ρ s) (χ s) E E') :
      AuxNs1974 j E' k := by
  obtain ⟨D, hD⟩ := h.exponent
  let c := (Int.castRingHom AuxNs1836).mapMatrix (m := κ)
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
  choose Y hY using fun a b => AuxNs1836.aux_sym_148 (x := E'.det) (y := (k • E'.adjugate) a b)
    ⟨X a b, (congrFun₂ adj a b).trans (zsmul_eq_mul _ _)⟩
  refine ⟨alt, pos, of Y, smul_right_injective _ (det_ne_zero_lem_22 pos) ?_⟩
  dsimp only
  rw [← smul_mul_assoc, show E'.det • of Y = k • E'.adjugate from (Matrix.ext hY).symm,
    smul_mul_assoc, adjugate_mul,
    smul_comm]

theorem AuxNs1974.aux_sym_339 (h : AuxNs1974 j E k) (d : k ∣ n) : AuxNs1974 j E n := by
  obtain ⟨D, hD⟩ := h.exponent
  obtain ⟨m, rfl⟩ := d
  exact ⟨h.1, h.2, m • D, by rw [smul_mul_assoc, hD, smul_smul, mul_comm]⟩

theorem AuxNs1000.aux_sym_339 (h : AuxNs1000 j k) (d : k ∣ n) : AuxNs1000 j n := fun φ => by
  obtain ⟨m, rfl⟩ := d
  exact (h (m • φ)).imp fun b e a => (e a).trans (by simp [mul_assoc])

theorem AuxNs1974.eq_of_matrix_trace_lem_3 (h : AuxNs1974 j E k) (k₀ : k ≠ 0)
    {α : RingAut (matrixSubringComapDef j)}
    (trace : ∀ a, (α a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (adjoint : ∀ a b : matrixSubringComapDef j, E * b = (a : Matrix κ κ ℤ)ᵀ * E →
      E * α b = (α a : Matrix κ κ ℤ)ᵀ * E)
    (trivial : ∀ a : matrixSubringComapDef j, (a : Matrix κ κ ℤ).map ((↑) : ℤ →
      ZMod 16) = (α a : Matrix κ κ ℤ).map (↑)) :
    α = 1 := by
  obtain ⟨D, hD⟩ := h.exponent
  have hD' : E * D = k • 1 := smul_right_injective _ (det_ne_zero_lem_22 h.positive) (by
    dsimp only
    rw [← mul_one (E * D), ← mul_smul_comm, smul_comm, ← mul_adjugate, mul_assoc, ← mul_assoc D, hD,
      smul_mul_assoc,
      one_mul, mul_smul_comm])
  refine RingEquiv.ext (aux_eq_lem_11527 (n := 16) (M := matrixSubringComapDef j)
    (.mk' (fun a => .mk' (fun b => (D * (a : Matrix κ κ ℤ)ᵀ * E * b).trace) fun b c => by
      simp [mul_add])
      fun a b => by ext; simp [mul_add, add_mul]) (fun a b => h.trace_eq_of_matrix_lem_25 k₀ hD _ _)
    (fun a a₀ => h.trace_lt_lem k₀ hD a.2 fun e => a₀ (Subtype.ext e)) α.toAddMonoidHom (fun a b =>
      ?_) (by decide)
    fun a => ?_)
  · have e : E * (D * (a : Matrix κ κ ℤ)ᵀ * E) = ((k • a : matrixSubringComapDef j) : Matrix κ κ ℤ)ᵀ * E := by
      rw [← mul_assoc, ← mul_assoc, hD', smul_mul_assoc, one_mul, AddSubgroupClass.coe_nsmul,
        transpose_smul]
    have q := congrArg (D * ·) (adjoint _ ⟨_, h.aux_mem_lem_538 h (k • a).2 e⟩ e)
    rw [← mul_assoc, hD, smul_mul_assoc, one_mul, map_nsmul, AddSubgroupClass.coe_nsmul (α a),
      transpose_smul,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc] at q
    have := trace (⟨_, h.aux_mem_lem_538 h (k • a).2 e⟩ * b)
    rwa [map_mul, Subring.coe_mul, show (α _).1 = _ from Matrix.ext fun x y =>
      nsmul_right_injective k₀ (congrFun₂ q x y)] at this
  · choose Y hY using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub (a.1 x y) ((α a).1 x y) 16).1
      (congrFun₂ (trivial a) x y)
    have e : (16 : ℕ) • of Y = (α a - a : matrixSubringComapDef j) :=
      Matrix.ext fun x y => (nsmul_eq_mul _ _).trans (hY x y).symm
    exact ⟨⟨of Y, aux_mem_lem_291 (n := 16) (by decide) (e ▸ (α a - a).2)⟩,
      eq_add_of_sub_eq' (Subtype.ext e.symm)⟩

theorem aux_lem_27443 (h : matrixTraceComputableDef) : matrixComputableCardDef := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun t => H (t + (16 ^ t) ^ t * 16), by
    fun_prop, fun κ G _ _ _ j ρ χ E t hκ dual aux_sym_5331 ⟨conj, keep⟩ lin => ?_⟩
  obtain ⟨α, hα⟩ := matrix_exists_lem_3 lin
  choose F alt pos conj using conj
  have hF s := aux_iff_lem_796.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (AuxNs1836.aux_sym_148 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : AuxNs1836) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : matrixSubringComapDef j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := AuxNs1836.aux_lem_266 (by
    rw [eq_of_matrix_lem_218, eq_of_matrix_lem_218, transpose_map, hα, hα, hF, hF, eq_of_matrix_lem_780,
      eq_of_matrix_lem_780, ← hF, ← hF,
      ← eq_of_matrix_lem_590, ← eq_of_matrix_lem_550, ← transpose_map, ← eq_of_matrix_lem_218,
        ← eq_of_matrix_lem_218, e])
  let π : AuxNs1836 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := AuxNs1836.aux_lem_266 (by
    rw [hF, hF, eq_of_matrix_lem_780, ← aux_iff_lem_796.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (aux_sym_5331.aux_sym_114 (alt 1) (pos 1) (conj 1)).eq_of_matrix_trace_lem_3 t.factorial_ne_zero (trace u)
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
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.aux_sym_339 d)
    (by rintro ⟨s⟩; exact (aux_sym_5331.aux_sym_114 (alt s) (pos s) (conj s)).aux_sym_339 d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => aux_iff_lem_796.2 ?_⟩
  change (Int.castRingHom AuxNs1836).mapMatrix _ = matrixDef_86 ρ χ γ
    ((Int.castRingHom AuxNs1836).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → AuxNs1836) =
      matrixDef_86 ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [eq_of_matrix_lem_218, eq_of_matrix_lem_218, transpose_map, hα, hF, eq_of_matrix_lem_590,
      eq_of_matrix_lem_550]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (eq_of_matrix_lem_780 ρ χ γ s _).symm).trans (term (γ * s)).symm

end AuxNs4304
