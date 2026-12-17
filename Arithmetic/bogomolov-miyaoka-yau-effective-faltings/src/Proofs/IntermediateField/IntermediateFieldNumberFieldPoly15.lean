import Proofs.NumberField.NumberFieldMatrixFinrankEq22
import Proofs.Matrix.MatrixDetFinrankLe4
import Proofs.NumberField.NumberFieldMatrixLinearMapEq8
import Proofs.Matrix.MatrixDetFinrankLe5
import Proofs.NumberField.NumberFieldMatrixDet25

namespace AuxNs4304

open Matrix AuxNs5799 Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def matrixDef_309 (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem mem_of_matrix_lem_37 {h_step_54886 : Type} [Fintype h_step_54886] {j'' : Matrix h_step_54886 h_step_54886 ℝ} {b : Matrix h_step_54886 κ' ℤ}
    (hb : b ∈ matrixDef_309 j' j'') (ha : a ∈ matrixDef_309 j j') : b * a ∈ matrixDef_309 j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [aux_eq_lem_6163, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem iff_of_matrix_lem_30 {a : Matrix κ κ ℤ} : a ∈ matrixDef_309 j j ↔ a ∈ matrixSubringComapDef j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem AuxNs186.aux_lem_9383 (h : AuxNs186 j E) (ha : a ∈ matrixDef_309 j j')
    (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← aux_eq_lem_6163, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h.fld_1968,
    aux_eq_lem_6163, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul,
      Matrix.mul_assoc]

theorem AuxNs186.aux_eq_lem_1748 (h : AuxNs186 j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg,
      mul_one]

theorem AuxNs186.aux_mem_lem_538 (h : AuxNs186 j E) (h' : AuxNs186 j' E')
    (ha : a ∈ matrixDef_309 j j') :
    E⁻¹ * aᵀ * E' ∈ matrixDef_309 j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u,
    ← Matrix.mul_assoc _ _ j',
    h.aux_lem_9383 ha, ← Matrix.mul_assoc _ j, h.aux_eq_lem_1748, Matrix.mul_assoc _ _ j',
      h'.aux_eq_lem_1748,
    ← aux_eq_lem_6163, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.fld_1968,
      aux_eq_lem_6163,
    transpose_map]

theorem AuxNs186.eq_of_matrix_lem_7 (h : AuxNs186 j E) (h' : AuxNs186 j' E')
    (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.fld_1968])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg,
    Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.fld_1968,
    nonsing_inv_mul_cancel_right _ _ h.fld_1968]

theorem AuxNs186.aux_eq_lem_4518 (h : AuxNs186 j E) (h' : AuxNs186 j' E') :
    ∃ ι : matrixDef_309 j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, h_step_22887, hW⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : matrixDef_309 j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_,
    fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h_step_22887)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.aux_lem_9383 b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [aux_eq_lem_6163, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv,
        transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem AuxNs186.aux_lem_4669 (h : AuxNs186 j E) (h' : AuxNs186 j' E')
    (dual : AuxNs1000 j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ matrixDef_309 j' j) (hB : B ∈ matrixDef_309 j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ matrixDef_309 j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * auxDef_7805 t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.aux_eq_lem_4518 h'
  obtain ⟨n, n₀, hn⟩ := norm_ne_zero_of_finrank_lem (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ :=
        dual (φ.comp (.mk' (fun x => ⟨_, mem_of_matrix_lem_37 (iff_of_matrix_lem_30.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.aux_mem_lem_538 h (mem_of_matrix_lem_37 hA (iff_of_matrix_lem_30.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, iff_of_matrix_lem_30.1 (mem_of_matrix_lem_37 m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        show (⟨_, _⟩ : matrixDef_309 j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one,
          AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.eq_of_matrix_lem_7 h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : matrixDef_309 j j' →+ Matrix κ' κ ℝ :=
    (Int.castAddHom ℝ).mapMatrix.comp (matrixDef_309 j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * auxDef_7805 t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i =>
    a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩))
      ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← aux_eq_lem_6163, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end AuxNs4304

namespace AuxNs4304

open Matrix AuxNs5799 Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem AuxNs5872.matrix_complex_eq_lem_47 {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}
    (p : AuxNs5872 P j)
    (p' : AuxNs5872 P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ matrixDef_309 j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun
      (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ →
    ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ →
        ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, eq_of_matrix_lem_157, eq_of_matrix_lem_157,
      eq_of_matrix_lem_157,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
        ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.aux_lem_114 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
      Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← complex_eq_of_matrix_lem_69, Matrix.mul_assoc, ← eq_of_matrix_lem_157, ha, eq_of_matrix_lem_157,
    ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem AuxNs186.sum_of_matrix_lem_2 (hE : AuxNs186 j E) (h_step_42058 : AuxNs186 j' E') {r : ℕ} {a : Fin r →
    Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ matrixDef_309 j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.aux_lem_9383 (ha i),
      Matrix.mul_assoc _ _ ((a i).map _),
      ← aux_eq_lem_6163]
    rfl
  rw [e]
  have aux_sym_1933 (i) := h_step_42058.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ =>
    aux_sym_1933 i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (aux_sym_1933 i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec,
    vecMul_vecMul] using h_step_42058.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem AuxNs186.aeval_sum_eq_of_poly_lem_3 (hE : AuxNs186 j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r →
    Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.fld_1968]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc,
        mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem computable_lem_475 : Computable auxDef_7730 := by
  have := computable_lem_555
  have : Computable auxDef_14166 := by
    unfold auxDef_14166
    fun_prop
  unfold auxDef_7730
  fun_prop

end AuxNs4304

section

open aux_sym_4781 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5247 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module Height
open scoped IntermediateField

variable {n : ℕ} {K : intermediateFieldDef_13} [NumberField K] {G : Type} [Monoid G] [Fintype G]
    {ρ : auxDef_1946 K →* G}

theorem number_field_finrank_iff_of_finset_lem_2 (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset aux_sym_7787, ∀ s : auxDef_1946 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : intermediateFieldDef_13) (_ : NumberField L), finrank ℚ L ≤ auxDef_10994 n ∧ ∀ s : auxDef_1946 K,
      (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : auxDef_1946 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by
        simp [mul_assoc]) }
  have one (s : auxDef_1946 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, aux_sym_5944⟩ := h
  obtain ⟨L, _, -, d, k⟩ :=
    AuxNs5712.number_field_finrank_iff_of_finset_lem (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (aux_sym_5944 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem number_field_finrank_le_of_finset_lem_4 (hK : finrank ℚ K ≤ n ∧
    (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset aux_sym_7787, ∀ s : auxDef_1946 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : auxDef_10727 K) (E : aux_decl_879 w) (s : auxDef_1946 K), n < E.p →
      ringHomPrimeNormDef_6 E.e 1 s.1 → ρ s = 1) :
    ∃ (L : intermediateFieldDef_13) (_ : NumberField L) (a : L), finrank ℚ L ≤ auxDef_2691 n ∧
      mulHeight₁ a ≤ auxDef_2691 n ∧
      ∀ s t : auxDef_1946 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := number_field_finrank_iff_of_finset_lem_2 hK.1 hG h
  have D := AuxNs5712.le_of_number_field_finrank_lem_16 d n.factorial_ne_zero fun p hp m =>
    hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine of_prime_lem_98 (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ =>
      (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : aux_sym_7787) = p by
        simp, map_natCast, AuxNs43.norm_iff_lem_4] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := ring_hom_complex_le_of_finrank_lem d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (AuxNs5247.finrank_le_of_ring_hom_complex_lem_2 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_,
      fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L aux_sym_7787)).toRatAlgHom =
    (algebraMap L aux_sym_7787).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩,
    mul_one]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem aux_le_lem_10553 {X T : Type} [Nonempty X] (S : Finset T) {R : X → X →
    Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x,
      hx⟩)⟩⟩

open Module Height in
theorem number_field_matrix_le_lem (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (level : auxDef_8533 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ listSumDef_2 g M H ∧
      ∀ (L : Type) [Field L] [NumberField L]
      (z : AuxNs4635 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * matrixComplexDef_84 z.Ω = matrixComplexDef_84 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := finset_sum_lem_13 (listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ :=
    aux_le_lem_10553 (Fintype.piFinset fun _ : auxDef_246 (Fin g) M × auxDef_246 (Fin g) M =>
    Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => AuxNs628 Ω' ∧ ∃ c : ℂ,
      aux_sym_1156 M Ω = c • aux_sym_1156 M Ω')
    (code := fun Ω t => AuxNs628 Ω ∧ t = fun b => aux_sym_1156 M Ω b.1 / aux_sym_1156 M Ω b.2) fun Ω Ω' t
      ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (aux_ne_zero_lem_1156 s (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀ 0)
      replace hb : aux_sym_1156 M Ω b ≠ 0 := fun q => hb (by
        rw [aux_eq_lem_15779 s, aux_decl_655, zero_add, show matrixComplexDef_110 _ _ = 0 from q,
          mul_zero, Pi.zero_apply])
      refine ⟨s', aux_sym_1156 M Ω b / aux_sym_1156 M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm,
        show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [listSumDef_2] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, aux_sym_6518, e⟩ := z.aux_sym_8965
    obtain ⟨l, a, o, r⟩ := ne_zero_of_finrank_ring_hom_lem z.i hd ((aux_le_lem_8101 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ aux_sym_6518,
      Function.comp_apply] using r)
    ⟨z.aux_sym_5808, rfl⟩
  exact ⟨Ω, mem, matrix_complex_eq_of_number_field_lem z M₀ level s q⟩

omit [DecidableEq κ] in
theorem AuxNs5872.of_matrix_complex_lem {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : AuxNs5872 P j)
    (h' : AuxNs5872 P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) :
      AuxNs246 j j' U := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

theorem eq_of_matrix_lem_108 {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) :
    C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def matrixZmodDef_9 (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) :=
  Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem eq_of_matrix_lem_200 {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : matrixZmodDef_9 k C = matrixZmodDef_9 k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def AuxNs5857 (k : ℕ) (x : Matrix (AuxNs257 g) (AuxNs257 g) ℝ × Matrix (AuxNs257 g) (AuxNs257 g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (AuxNs257 g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (AuxNs257 g) (AuxNs257 g) ℤ), IsUnit N.det ∧
    AuxNs5872 (N * (matrixComplexDef_84 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧
      D * C = k • 1 ∧
      matrixZmodDef_9 k C = t.2

theorem AuxNs5857.aux_lem_392 (k₀ : k ≠ 0) {x y : Matrix (AuxNs257 g) (AuxNs257 g) ℝ × Matrix (AuxNs257 g)
    (AuxNs257 g) ℤ} {t}
    (hx : AuxNs5857 k x t) (hy : AuxNs5857 k y t) :
      ∃ a, IsUnit a ∧ AuxNs246 x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := eq_of_matrix_lem_200 (eq_of_matrix_lem_108 k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := eq_of_matrix_lem_200 (eq_of_matrix_lem_108 k₀ d) (r'.trans r.symm)
  have aux_sym_1303 : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b aux_sym_1303, p.of_matrix_complex_lem p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem of_matrix_det_lem_46 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (AuxNs257 g)
    (AuxNs257 g) ℤ} {j}
    (d : N.det ≠ 0) (p : AuxNs5872 (N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ))) j)
      (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * matrixComplexDef_84 Ω = matrixComplexDef_84 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) :
      AuxNs5857 k (j, E) (Ω', matrixZmodDef_9 k (U * C)) := by
  have m (X Y : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := matrixComplexDef_84 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (AuxNs257 g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (matrixComplexDef_84 Ω'), ← m,
      mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module in
theorem AuxNs769.aux_lem_23551 {K : intermediateFieldDef_13} [NumberField K] {A : SchemeStruct7 K}
    {σ : K →+* ℂ} {U}
    {t : Fin (auxDef_10826 A) → _} {u : _ →+ AuxNs3789 A σ} {b n : ℕ} {Ω}
      (h : AuxNs769 u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : auxDef_10826 A ≤ b)
    (good : ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p → auxDef_2373 A w)
    (x : RingHomComplexDerivStruct2 (U := U) t u) :
      ∃ (L : intermediateFieldDef_13) (_ : NumberField L) (z : AuxNs4635 _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ auxDef_6245 (b + M + k) := by
  obtain ⟨h_step_54887, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    AuxNs4048.number_field_alg_hom_eq_zero_of_matrix_lem (A := AuxNs4048.auxDef_3296 A) (g := auxDef_10826 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    number_field_finrank_le_of_matrix_lem_4 (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by
      omega) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.aux_lem_18994 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_lem_16211 k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_lem_154 : Computable auxDef_8533 := by
  have h : Computable fun g => auxDef_10764 g 2 := computable_lem_690.comp .id (.const 2)
  unfold auxDef_8533
  exact ComputableListNs.computable_lem_804 (.const 2) (ComputableListNs.computable_lem_802
    (ComputableListNs.computable_lem_804 (by fun_prop) h))

end AuxNs4304

end
