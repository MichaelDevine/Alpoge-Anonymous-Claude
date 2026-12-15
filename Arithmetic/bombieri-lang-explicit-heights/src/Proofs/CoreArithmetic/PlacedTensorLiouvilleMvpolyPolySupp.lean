module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZero

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} {q : ℕ}

abbrev mvpolyPolySuppDef (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem core_arithmetic_iff_lem_1008 {r : ℕ} (hr : r < q) {e j : ℕ} : j < mvpolyPolySuppDef q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem core_arithmetic_eq_lem_25094 {r : ℕ} (hr : r < q) (e : ℕ) : mvpolyPolySuppDef q r (e + q) = mvpolyPolySuppDef q r e + 1 := by
  rw [mvpolyPolySuppDef, mvpolyPolySuppDef, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem core_arithmetic_eq_lem_15738 {r : ℕ} (hr : r < q) (m : ℕ) : mvpolyPolySuppDef q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (core_arithmetic_iff_lem_1008 hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def IsArtinGaloisLtPred2 (e : ℕ) (r : Fin q) (j : Fin (mvpolyPolySuppDef q r e)) : Fin e := ⟨q * j + r, (core_arithmetic_iff_lem_1008 r.2).1 j.2⟩

theorem core_arithmetic_eq_of_bij_lem_2 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (mvpolyPolySuppDef q r e) => IsArtinGaloisLtPred2 e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (core_arithmetic_iff_lem_1008 (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem card_ne_of_sum_lem (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, mvpolyPolySuppDef q r e = e := by
  simpa using Fintype.card_of_bijective (core_arithmetic_eq_of_bij_lem_2 hq e)

theorem core_arithmetic_ne_lem_214 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → mvpolyPolySuppDef q r e = e / q ∧ mvpolyPolySuppDef q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → mvpolyPolySuppDef q r (e + 1) = mvpolyPolySuppDef q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (core_arithmetic_iff_lem_1008 (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [core_arithmetic_iff_lem_1008 r.2, core_arithmetic_iff_lem_1008 r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem sum_lt_lem_6 (a : ConvexMeasureNs1988 M) (e : ℕ) : a.pull q e = IsMatrixLinearIffPred68 (IsArtinGaloisLtPred2 e) fun r : Fin q => a (mvpolyPolySuppDef q r e) := by
  refine iInf_congr fun r => congrArg (tensorLiouvilleDef_10 · _) ?_
  ext j i
  simp [IsCoreArithmeticExistsPred22, IsCoreArithmeticExistsPred526, IsArtinGaloisLtPred2, Fin.ext_iff]

theorem matrix_le_of_sum_lem (hq : 0 < q) (a : ConvexMeasureNs1988 M) (e : ℕ) : matrixLinearDef_900 (a.pull q e) = ∑ r : Fin q, matrixLinearDef_900 (a (mvpolyPolySuppDef q r e)) := by
  rw [sum_lt_lem_6, sum_mem_lem_1420 (core_arithmetic_eq_of_bij_lem_2 hq e)]

theorem matrix_linear_le_lem_720 (hq : 0 < q) {a a' : ConvexMeasureNs1988 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (mvpolyPolySuppDef q r e)).map (t.submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r)) ≤ a' (mvpolyPolySuppDef q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [sum_lt_lem_6, sum_lt_lem_6]
  exact matrix_linear_le_of_matrix_lem_20 _ fun r' => matrix_linear_le_of_matrix_lem_68 (core_arithmetic_eq_of_bij_lem_2 hq e) (h r')

theorem coeff_eq_of_nat_deg_lem_50 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu core_arithmetic_eq_lem_15176 => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, core_arithmetic_eq_lem_15176]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem coeff_eq_of_nat_deg_lem_44 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (det_ne_zero_of_lin_indep_lem f n).submatrix (IsArtinGaloisLtPred2 n r) id = P.coeff r • det_ne_zero_of_lin_indep_lem u (mvpolyPolySuppDef q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (coeff_eq_of_nat_deg_lem_50 hP (u j) i r.2)

theorem coeff_eq_lem_362 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (matrixCoeffDef_6 (X ^ k : K[X]) e e').submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • matrixCoeffDef_6 (X ^ ((k + r) / q)) (mvpolyPolySuppDef q r e) (mvpolyPolySuppDef q r' e') := by
  refine coeff_eq_of_nat_deg_lem_44 (f := fun j => X ^ k * X ^ (IsArtinGaloisLtPred2 e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [IsArtinGaloisLtPred2, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem coeff_eq_lem_694 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (matrixCoeffDef_6 (expand K q u) e e').submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • matrixCoeffDef_6 u (mvpolyPolySuppDef q r e) (mvpolyPolySuppDef q r' e') := by
  refine coeff_eq_of_nat_deg_lem_44 (f := fun j => expand K q u * X ^ (IsArtinGaloisLtPred2 e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [IsArtinGaloisLtPred2, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : ConvexMeasureNs1988 M}

theorem core_arithmetic_le_lem_1320 (hq : 0 < q) (h : a.ConvexMeasureNs82) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (matrixCoeffDef_6 (X ^ k) e e') ≤ a.pull q e' := by
  refine matrix_linear_le_lem_720 hq fun r' r => ?_
  rw [coeff_eq_lem_362 hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine core_arithmetic_le_of_nat_deg_lem_2 h fun j hj => (core_arithmetic_iff_lem_1008 r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [core_arithmetic_iff_lem_1008 r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, matrix_abs_lt_lem_54]
    exact bot_le

theorem core_arithmetic_eq_lem_18038 (hq : 0 < q) (h : a.ConvexMeasureNs82) : (a.pull q).ConvexMeasureNs82 := fun α β e => by
  have : matrixDef_328 α β e = α • matrixCoeffDef_6 (X ^ 1) e (e + 1) + β • matrixCoeffDef_6 (X ^ 0) e (e + 1) := by
    ext i j
    simp [matrix_coeff_eq_lem_4, matrixCoeffDef_6, add_mul, mul_assoc]
  rw [this]
  exact (matrix_sum_le_lem _ _ _).trans (sup_le
    ((core_arithmetic_le_lem_4274 _ _ _).trans (core_arithmetic_le_lem_1320 hq h (by omega)))
    ((core_arithmetic_le_lem_4274 _ _ _).trans (core_arithmetic_le_lem_1320 hq h (by omega))))

theorem core_arithmetic_le_lem_5712 (hq : 0 < q) {u : K[X]} (h : CoreArithmeticNs426 a u 1) (e : ℕ) :
    (a.pull q (e + q)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [sum_lt_lem_6] at hx ⊢
  refine (matrix_linear_iff_lem_550 _).2 fun r => ?_
  rw [← h.comap_eq _ _ (core_arithmetic_eq_lem_25094 r.2 e)]
  have hr : arithmeticAction M.W ((matrixCoeffDef_6 (expand K q u) e (e + q)).submatrix (IsArtinGaloisLtPred2 _ r) id) x ∈ (a _).1 :=
    (matrix_linear_iff_lem_550 _).1 (matrix_linear_iff_of_matrix_lem.1 hx) r
  rw [sum_eq_of_matrix_lem_80 (core_arithmetic_eq_of_bij_lem_2 hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [coeff_eq_lem_694] using hr
  · simp [coeff_eq_lem_694, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem core_arithmetic_eq_lem_20020 (Λ : ConvexMeasureNs412 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.det_deriv_iff_lem, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.det_deriv_iff_lem, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem core_arithmetic_ne_zero_lem_720 (Λ : ConvexMeasureNs412 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem nat_deg_ne_zero_lem_30 (Λ : ConvexMeasureNs412 K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := fun α β e h₀ => by
  have hmul := core_arithmetic_eq_lem_18038 Λ.q_pos (core_arithmetic_eq_zero_lem_676 h)
  refine le_antisymm ?_ (matrix_iff_lem_18.1 (hmul α β e))
  refine le_trans ?_ (core_arithmetic_le_lem_5712 Λ.q_pos (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 h (core_arithmetic_ne_zero_lem_720 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := matrix_nat_deg_le_lem_12 α β
  rw [← core_arithmetic_eq_lem_20020, ← pow_sub_one_mul hq.ne', ← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e + 1) (by omega), ← submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4]
  refine matrix_le_lem_8 _ (matrix_iff_lem_18.1 (core_arithmetic_le_of_nat_deg_lem_2 hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
