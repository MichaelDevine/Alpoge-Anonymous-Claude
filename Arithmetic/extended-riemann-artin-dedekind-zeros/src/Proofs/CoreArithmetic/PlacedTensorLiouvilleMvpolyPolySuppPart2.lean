module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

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

private theorem matrix_eq_lem_520 {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem core_arithmetic_iff_lem_1008 {r : ℕ} (hr : r < q) {e j : ℕ} : j < mvpolyPolySuppDef q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, mvpolyPolySuppDef, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem core_arithmetic_eq_lem_25094 {r : ℕ} (hr : r < q) (e : ℕ) : mvpolyPolySuppDef q r (e + q) = mvpolyPolySuppDef q r e + 1 := by
  rw [mvpolyPolySuppDef, mvpolyPolySuppDef, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem core_arithmetic_eq_lem_15738 {r : ℕ} (hr : r < q) (m : ℕ) : mvpolyPolySuppDef q r (q * m) = m := by
  rw [mvpolyPolySuppDef, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def IsArtinGaloisLtPred2 (e : ℕ) (r : Fin q) (j : Fin (mvpolyPolySuppDef q r e)) : Fin e := ⟨q * j + r, (core_arithmetic_iff_lem_1008 r.2).1 j.2⟩

theorem core_arithmetic_eq_of_bij_lem_2 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (mvpolyPolySuppDef q r e) => IsArtinGaloisLtPred2 e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (matrix_eq_lem_520 r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (core_arithmetic_iff_lem_1008 (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem card_ne_of_sum_lem (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, mvpolyPolySuppDef q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (core_arithmetic_eq_of_bij_lem_2 hq e))

private theorem coeff_sum_mem_of_mvpoly_poly_lem_54 {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : mvpolyPolySuppDef
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((core_arithmetic_iff_lem_1008 hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((core_arithmetic_iff_lem_1008 hr).2 ((h _).1 hc)))

theorem core_arithmetic_ne_lem_214 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → mvpolyPolySuppDef q r e = e / q ∧ mvpolyPolySuppDef q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → mvpolyPolySuppDef q r (e + 1) = mvpolyPolySuppDef q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => coeff_sum_mem_of_mvpoly_poly_lem_54 r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨coeff_sum_mem_of_mvpoly_poly_lem_54 hm e fun j => ?_, coeff_sum_mem_of_mvpoly_poly_lem_54 hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [core_arithmetic_iff_lem_1008 r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem sum_lt_lem_6 (a : ConvexMeasureNs1988 M) (e : ℕ) : a.pull q e = IsMatrixLinearIffPred68 (IsArtinGaloisLtPred2 e) fun r : Fin q =>
    a (mvpolyPolySuppDef q r e) := by
  unfold ConvexMeasureNs1988.pull IsMatrixLinearIffPred68
  congr 1
  funext r
  congr 1
  ext j i
  simp only [IsCoreArithmeticExistsPred22, IsCoreArithmeticExistsPred526, IsArtinGaloisLtPred2]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem matrix_le_of_sum_lem (hq : 0 < q) (a : ConvexMeasureNs1988 M) (e : ℕ) : matrixLinearDef_900 (a.pull q e) = ∑ r : Fin q,
    matrixLinearDef_900 (a (mvpolyPolySuppDef q r e)) := by
  rw [sum_lt_lem_6, sum_mem_lem_1420 (core_arithmetic_eq_of_bij_lem_2 hq e)]

theorem matrix_linear_le_lem_720 (hq : 0 < q) {a a' : ConvexMeasureNs1988 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (mvpolyPolySuppDef q r e)).map (t.submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r)) ≤
        a' (mvpolyPolySuppDef q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [sum_lt_lem_6, sum_lt_lem_6]
  exact matrix_linear_le_of_matrix_lem_20 _ fun r' => matrix_linear_le_of_matrix_lem_68 (core_arithmetic_eq_of_bij_lem_2 hq e) fun r => h r' r

theorem coeff_eq_of_nat_deg_lem_50 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc coeff_ne_zero_of_val_lem
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (matrix_eq_lem_520 (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) coeff_ne_zero_of_val_lem
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem coeff_eq_of_nat_deg_lem_44 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (det_ne_zero_of_lin_indep_lem f n).submatrix (IsArtinGaloisLtPred2 n r) id = P.coeff r • det_ne_zero_of_lin_indep_lem u (mvpolyPolySuppDef q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, det_ne_zero_of_lin_indep_lem, IsArtinGaloisLtPred2, id, h]
  exact coeff_eq_of_nat_deg_lem_50 hP _ _ r.2

theorem coeff_eq_lem_362 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (matrixCoeffDef_6 (X ^ k : K[X]) e e').submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • matrixCoeffDef_6 (X ^ ((k + r) / q)) (mvpolyPolySuppDef q r e)
          (mvpolyPolySuppDef q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, matrixCoeffDef_6, IsArtinGaloisLtPred2]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact coeff_eq_of_nat_deg_lem_50 (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem coeff_eq_lem_694 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (matrixCoeffDef_6 (expand K q u) e e').submatrix (IsArtinGaloisLtPred2 e' r') (IsArtinGaloisLtPred2 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • matrixCoeffDef_6 u (mvpolyPolySuppDef q r e) (mvpolyPolySuppDef q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, matrixCoeffDef_6, IsArtinGaloisLtPred2]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact coeff_eq_of_nat_deg_lem_50 (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : ConvexMeasureNs1988 M}

theorem core_arithmetic_le_lem_1320 (hq : 0 < q) (h : a.ConvexMeasureNs82) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (matrixCoeffDef_6 (X ^ k) e e') ≤ a.pull q e' := by
  refine matrix_linear_le_lem_720 hq fun r' r => ?_
  rw [coeff_eq_lem_362 hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine core_arithmetic_le_of_nat_deg_lem_2 h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (core_arithmetic_iff_lem_1008 r'.2).2 ?_
    have h1 := (core_arithmetic_iff_lem_1008 r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine matrix_linear_iff_lem_580.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := polynomial_rings_iff_lem_6.1 hx
    rw [matrix_eq_zero_lem_84]
    exact zero_mem _

theorem core_arithmetic_eq_lem_18038 (hq : 0 < q) (h : a.ConvexMeasureNs82) : (a.pull q).ConvexMeasureNs82 := by
  intro α β e
  have hs : matrixDef_328 α β e = α • matrixCoeffDef_6 (X ^ 1 : K[X]) e (e + 1) + β • matrixCoeffDef_6 (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [matrixDef_328, matrixCoeffDef_6, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (matrix_sum_le_lem _ _ _).trans (sup_le ?_ ?_) <;>
    exact (core_arithmetic_le_lem_4274 _ _ _).trans (core_arithmetic_le_lem_1320 hq h (by omega))

theorem core_arithmetic_le_lem_5712 (hq : 0 < q) {u : K[X]} (h : CoreArithmeticNs426 a u 1) (e : ℕ) :
    (a.pull q (e + q)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [sum_lt_lem_6, sum_lt_lem_6]
  refine matrix_linear_iff_lem_580.2 fun x hx => (matrix_linear_iff_lem_550 _).2 fun r => ?_
  have hx' := (matrix_linear_iff_lem_550 _).1 (matrix_linear_iff_of_matrix_lem.1 hx) r
  show x ∘ IsArtinGaloisLtPred2 e r ∈ (a (mvpolyPolySuppDef q r e)).1
  rw [← h.comap_eq _ _ (core_arithmetic_eq_lem_25094 r.2 e), matrix_linear_iff_of_matrix_lem]
  convert hx' using 1
  rw [show arithmeticAction M.W (matrixCoeffDef_6 (expand K q u) e (e + q)) x ∘ IsArtinGaloisLtPred2 (e + q) r =
      arithmeticAction M.W ((matrixCoeffDef_6 (expand K q u) e (e + q)).submatrix (IsArtinGaloisLtPred2 (e + q) r) id) x from rfl,
    sum_eq_of_matrix_lem_80 (core_arithmetic_eq_of_bij_lem_2 hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, coeff_eq_lem_694,
      coeff_X_pow]
    simp
  · intro r'' _ coeff_ne_zero_of_val_lem
    have hr : (r : ℕ) ≠ r'' := fun h => coeff_ne_zero_of_val_lem (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, coeff_eq_lem_694,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem core_arithmetic_eq_lem_20020 (Λ : ConvexMeasureNs412 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.det_deriv_iff_lem, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.det_deriv_iff_lem α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem core_arithmetic_ne_zero_lem_720 (Λ : ConvexMeasureNs412 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem nat_deg_ne_zero_lem_30 (Λ : ConvexMeasureNs412 K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).ConvexMeasureNs82 := core_arithmetic_eq_lem_18038 hq (core_arithmetic_eq_zero_lem_676 h)
  refine le_antisymm ?_ (submodule_matrix_iff_lem_4.1 (hm α β e))
  have hl := matrix_nat_deg_le_lem_12 α β
  have hT : matrixCoeffDef_6 ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * matrixDef_328 α β e =
      matrixCoeffDef_6 (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', core_arithmetic_eq_lem_20020]
  refine le_trans ?_ (core_arithmetic_le_lem_5712 hq (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 h (core_arithmetic_ne_zero_lem_720 Λ hαβ)) e)
  rw [← hT, ← submodule_matrix_abs_lt_lem]
  refine matrix_le_lem_8 _ (submodule_matrix_iff_lem_4.1 (core_arithmetic_le_of_nat_deg_lem_2 hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
