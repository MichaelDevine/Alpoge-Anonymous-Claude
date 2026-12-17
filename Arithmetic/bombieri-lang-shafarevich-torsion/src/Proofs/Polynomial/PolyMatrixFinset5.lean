module

public import Proofs.Polynomial.PolyMatrixFinset

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} {q : ℕ}

abbrev aux_sym_272 (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem aux_iff_lem_1999 {r : ℕ} (hr : r < q) {e j : ℕ} : j < aux_sym_272 q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem aux_lem_32506 {r : ℕ} (hr : r < q) (e : ℕ) : aux_sym_272 q r (e + q) = aux_sym_272 q r e + 1 := by
  rw [aux_sym_272, aux_sym_272, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem aux_lem_20336 {r : ℕ} (hr : r < q) (m : ℕ) : aux_sym_272 q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (aux_iff_lem_1999 hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def aux_sym_204 (e : ℕ) (r : Fin q) (j : Fin (aux_sym_272 q r e)) : Fin e := ⟨q * j + r, (aux_iff_lem_1999 r.2).1 j.2⟩

theorem aux_bijective_lem_26 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (aux_sym_272 q r e) => aux_sym_204 e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (aux_iff_lem_1999 (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_lem_53 (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, aux_sym_272 q r e = e := by
  simpa using Fintype.card_of_bijective (aux_bijective_lem_26 hq e)

theorem aux_ne_lem_223 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → aux_sym_272 q r e = e / q ∧ aux_sym_272 q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → aux_sym_272 q r (e + 1) = aux_sym_272 q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (aux_iff_lem_1999 (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [aux_iff_lem_1999 r.2, aux_iff_lem_1999 r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem aux_eq_lem_641 (a : AuxStruct302 M) (e : ℕ) : a.pull q e = iInfDef_4 (aux_sym_204 e) fun r : Fin q => a (aux_sym_272 q r e) := by
  refine iInf_congr fun r => congrArg (aux_sym_254 · _) ?_
  ext j i
  simp [aux_sym_357, aux_sym_10991, aux_sym_204, Fin.ext_iff]

theorem sum_eq_lem_807 (hq : 0 < q) (a : AuxStruct302 M) (e : ℕ) : aux_sym_6360 (a.pull q e) = ∑ r : Fin q, aux_sym_6360 (a (aux_sym_272 q r e)) := by
  rw [aux_eq_lem_641, sum_eq_lem_615 (aux_bijective_lem_26 hq e)]

theorem aux_le_lem_3067 (hq : 0 < q) {a a' : AuxStruct302 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (aux_sym_272 q r e)).map (t.submatrix (aux_sym_204 e' r') (aux_sym_204 e r)) ≤ a' (aux_sym_272 q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [aux_eq_lem_641, aux_eq_lem_641]
  exact le_of_matrix_lem_88 _ fun r' => le_of_matrix_lem_168 (aux_bijective_lem_26 hq e) (h r')

theorem coeff_eq_of_poly_lem_52 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu aux_sym_6589 => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, aux_sym_6589]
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

theorem coeff_eq_of_poly_lem_41 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (aux_sym_3327 f n).submatrix (aux_sym_204 n r) id = P.coeff r • aux_sym_3327 u (aux_sym_272 q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (coeff_eq_of_poly_lem_52 hP (u j) i r.2)

theorem poly_coeff_lem_6 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (polyMatrixCoeffDef_3 (X ^ k : K[X]) e e').submatrix (aux_sym_204 e' r') (aux_sym_204 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • polyMatrixCoeffDef_3 (X ^ ((k + r) / q)) (aux_sym_272 q r e) (aux_sym_272 q r' e') := by
  refine coeff_eq_of_poly_lem_41 (f := fun j => X ^ k * X ^ (aux_sym_204 e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [aux_sym_204, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem poly_coeff_lem_12 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (polyMatrixCoeffDef_3 (expand K q u) e e').submatrix (aux_sym_204 e' r') (aux_sym_204 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • polyMatrixCoeffDef_3 u (aux_sym_272 q r e) (aux_sym_272 q r' e') := by
  refine coeff_eq_of_poly_lem_41 (f := fun j => expand K q u * X ^ (aux_sym_204 e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [aux_sym_204, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : AuxStruct302 M}

theorem aux_le_lem_1908 (hq : 0 < q) (h : a.AuxNs387) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (polyMatrixCoeffDef_3 (X ^ k) e e') ≤ a.pull q e' := by
  refine aux_le_lem_3067 hq fun r' r => ?_
  rw [poly_coeff_lem_6 hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine le_of_poly_lem_65 h fun j hj => (aux_iff_lem_1999 r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [aux_iff_lem_1999 r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, matrix_eq_lem_244]
    exact bot_le

theorem aux_lem_23389 (hq : 0 < q) (h : a.AuxNs387) : (a.pull q).AuxNs387 := fun α β e => by
  have : auxDef_4167 α β e = α • polyMatrixCoeffDef_3 (X ^ 1) e (e + 1) + β • polyMatrixCoeffDef_3 (X ^ 0) e (e + 1) := by
    ext i j
    simp [aux_sym_1805, polyMatrixCoeffDef_3, add_mul, mul_assoc]
  rw [this]
  exact (le_of_matrix_lem _ _ _).trans (sup_le
    ((aux_le_lem_6595 _ _ _).trans (aux_le_lem_1908 hq h (by omega)))
    ((aux_le_lem_6595 _ _ _).trans (aux_le_lem_1908 hq h (by omega))))

theorem le_of_poly_lem_112 (hq : 0 < q) {u : K[X]} (h : AuxNs809 a u 1) (e : ℕ) :
    (a.pull q (e + q)).aux_sym_254 (polyMatrixCoeffDef_3 (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [aux_eq_lem_641] at hx ⊢
  refine (aux_iff_lem_922 _).2 fun r => ?_
  rw [← h.comap_eq _ _ (aux_lem_32506 r.2 e)]
  have hr : aux_sym_47 M.W ((polyMatrixCoeffDef_3 (expand K q u) e (e + q)).submatrix (aux_sym_204 _ r) id) x ∈ (a _).1 :=
    (aux_iff_lem_922 _).1 (iff_of_matrix_lem.1 hx) r
  rw [sum_eq_of_matrix_lem_18 (aux_bijective_lem_26 hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [poly_coeff_lem_12] using hr
  · simp [poly_coeff_lem_12, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem aux_eq_lem_12900 (Λ : AuxNs1460 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.aux_sym_5963, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.aux_sym_5963, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem aux_ne_zero_lem_1080 (Λ : AuxNs1460 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem aux_lem_18807 (Λ : AuxNs1460 K) (h : a.aux_sym_305) : (a.pull Λ.q).aux_sym_305 := fun α β e h₀ => by
  have hmul := aux_lem_23389 Λ.q_pos (aux_lem_21086 h)
  refine le_antisymm ?_ (iff_of_matrix_lem_7.1 (hmul α β e))
  refine le_trans ?_ (le_of_poly_lem_112 Λ.q_pos (AuxNs809.aux_sym_378 h (aux_ne_zero_lem_1080 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := poly_le_lem_183 α β
  rw [← aux_eq_lem_12900, ← pow_sub_one_mul hq.ne', ← eq_of_poly_lem_68 _ (e' := e + 1) (by omega), ← aux_eq_lem_255, aux_sym_1805]
  refine aux_lem_427 _ (iff_of_matrix_lem_7.1 (le_of_poly_lem_65 hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end AuxNs777
end aux_sym_10033
end aux_sym_4249
