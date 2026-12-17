import Proofs.NumberField.NumberFieldMatrixDet10
import Proofs.Matrix.MatrixComplexFinset11

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def matrixLinearMapDef_7 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem aux_eq_lem_8643 (a : V (Fin g)) :
    Sum.elim (matrixLinearMapDef_7 Φ a).1 (matrixLinearMapDef_7 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem aux_eq_lem_7017 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', matrixLinearMapDef_7 Φ (aux_sym_5846 l) = aux_sym_5846 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (aux_eq_lem_8643 Φ _) (.inl i)).trans (by simp [aux_sym_5846, mulVec, dotProduct])
  · exact (congrFun (aux_eq_lem_8643 Φ _) (.inr i)).trans (by simp [aux_sym_5846, mulVec, dotProduct])

theorem eq_of_matrix_complex_lem_105 {A : Matrix (Fin h) (Fin g) ℂ} (e : A * matrixComplexDef_84 Ω = matrixComplexDef_84 W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : aux_sym_5201 W (matrixLinearMapDef_7 Φ a) = A *ᵥ aux_sym_5201 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      aux_sym_5201 X a = matrixComplexDef_84 X *ᵥ aux_sym_822 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, aux_eq_lem_8643, ← mulVec_mulVec]
  congr 1
  ext i
  simp [aux_sym_822, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem aux_eq_lem_14974 (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem sum_eq_of_matrix_lem_69 {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (matrixLinearMapDef_7 (Φ i) a) (matrixLinearMapDef_7 (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [aux_eq_lem_14974, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_14974, aux_eq_lem_8643, aux_eq_lem_8643, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem AuxNs5164.complex_lem_56 (s : AuxNs5164 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : aux_sym_6119 (Fin g) (2 * k) → ℂ) (s : _ → Fin r → aux_sym_6119 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * aux_sym_1156 M Ω b = ∑ d, u d * ∏ i, aux_sym_1156 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 hW even_two two_ne_zero 0)
  rw [aux_eq_lem_13289 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • matrixLinearMapDef_7 (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, aux_eq_lem_6377, aux_eq_lem_9227, ← Finset.mul_sum, sum_eq_of_matrix_lem_69 hΦ]
    field_simp
  have aux_sym_5811 := aux_sym_8435.aux_decl_100 h_step_54887 (fun _ => hW) (fun _ => hW.aux_sym_5811.aux_sym_79 hW (aux_sym_283 β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, complex_eq_lem_304, eq_of_matrix_complex_lem_105 _ (hA i), smul_mulVec]; rfl) form
  choose c hc using aux_sym_5281 (m := 2 * k) h_step_54887 (even_two_mul k) aux_sym_5811 fun l => funext fun x => by
    obtain ⟨w, hw⟩ := aux_sym_9272 β
    have shift (i) : aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 W) (T i (x + ((2 * k : ℕ) : ℝ) • aux_sym_5846 l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • aux_sym_5846 l)) (T i x) : ℝ)) * aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 W) (T i x) := by
      obtain ⟨l', e⟩ := aux_eq_lem_7017 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • aux_sym_5846 l) = aux_sym_5846 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, aux_eq_lem_10001]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, complex_eq_lem_250 hW, ← aux_lem_5761, ← aux_lem_32162, ← aux_lem_32162, ← aux_eq_lem_6377,
        show (2 : ℝ) • aux_sym_283 β = aux_sym_5846 w from hw, aux_eq_lem_5543, one_mul]
      congr 1
      refine eq_of_complex_lem_13 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [aux_sym_79, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem, ← mul_assoc, ← aux_lem_32162,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, aux_eq_lem_5043, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (complex_card_eq_lem_9 (m := 2 * k) (F := fun a => ∏ i, aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : aux_sym_6119 (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : aux_sym_6119 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 W) (T i (aux_sym_283 b - aux_sym_283 e + aux_sym_5846 (up d))) = u * aux_sym_1156 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := aux_eq_lem_7017 (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert complex_eq_lem_380 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [aux_decl_185, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, aux_lem_8507, aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, aux_eq_lem_10001,
      aux_sym_10726, aux_sym_10726]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (aux_sym_283 b - aux_sym_283 e) := by simpa [sub_eq_add_neg] using aux_lem_3293 (aux_lem_7882 b) (aux_lem_31831 (aux_lem_7882 e) (-1))
  refine ⟨_, s, fun d => (aux_lem_21206 (aux_lem_7882 e) rat (-1)).mul
    ((aux_lem_21206 (aux_lem_7882 e) (aux_lem_4014 (up d)) (-2)).mul ((aux_lem_26483 ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((aux_lem_21206 (aux_lem_4014 (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (aux_sym_283 b - aux_sym_283 e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_79.eq_1 1 (aux_sym_5846 _), aux_sym_79.eq_1 1 (aux_sym_283 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← aux_lem_32162, neg_mul, neg_add_cancel, aux_eq_lem_5043, one_mul, aux_sym_1156]

end AuxNs4304
