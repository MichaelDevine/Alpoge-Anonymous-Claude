module
public import Proofs.Polynomial.PolyMatrixFinset9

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

private theorem aux_lem_5426 {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem aux_iff_lem_1999 {r : ℕ} (hr : r < q) {e j : ℕ} : j < aux_sym_272 q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, aux_sym_272, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem aux_lem_32506 {r : ℕ} (hr : r < q) (e : ℕ) : aux_sym_272 q r (e + q) = aux_sym_272 q r e + 1 := by
  rw [aux_sym_272, aux_sym_272, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem aux_lem_20336 {r : ℕ} (hr : r < q) (m : ℕ) : aux_sym_272 q r (q * m) = m := by
  rw [aux_sym_272, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def aux_sym_204 (e : ℕ) (r : Fin q) (j : Fin (aux_sym_272 q r e)) : Fin e := ⟨q * j + r, (aux_iff_lem_1999 r.2).1 j.2⟩

theorem aux_bijective_lem_26 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (aux_sym_272 q r e) => aux_sym_204 e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (aux_lem_5426 r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (aux_iff_lem_1999 (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem sum_lem_53 (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, aux_sym_272 q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (aux_bijective_lem_26 hq e))

private theorem aux_sym_8592 {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : aux_sym_272
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((aux_iff_lem_1999 hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((aux_iff_lem_1999 hr).2 ((h _).1 hc)))

theorem aux_ne_lem_223 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → aux_sym_272 q r e = e / q ∧ aux_sym_272 q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → aux_sym_272 q r (e + 1) = aux_sym_272 q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => aux_sym_8592 r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨aux_sym_8592 hm e fun j => ?_, aux_sym_8592 hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [aux_iff_lem_1999 r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem aux_eq_lem_641 (a : AuxStruct302 M) (e : ℕ) : a.pull q e = iInfDef_4 (aux_sym_204 e) fun r : Fin q =>
    a (aux_sym_272 q r e) := by
  unfold AuxStruct302.pull iInfDef_4
  congr 1
  funext r
  congr 1
  ext j i
  simp only [aux_sym_357, aux_sym_10991, aux_sym_204]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem sum_eq_lem_807 (hq : 0 < q) (a : AuxStruct302 M) (e : ℕ) : aux_sym_6360 (a.pull q e) = ∑ r : Fin q,
    aux_sym_6360 (a (aux_sym_272 q r e)) := by
  rw [aux_eq_lem_641, sum_eq_lem_615 (aux_bijective_lem_26 hq e)]

theorem aux_le_lem_3067 (hq : 0 < q) {a a' : AuxStruct302 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (aux_sym_272 q r e)).map (t.submatrix (aux_sym_204 e' r') (aux_sym_204 e r)) ≤
        a' (aux_sym_272 q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [aux_eq_lem_641, aux_eq_lem_641]
  exact le_of_matrix_lem_88 _ fun r' => le_of_matrix_lem_168 (aux_bijective_lem_26 hq e) fun r => h r' r

theorem coeff_eq_of_poly_lem_52 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc aux_sym_8036
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (aux_lem_5426 (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) aux_sym_8036
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem coeff_eq_of_poly_lem_41 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (aux_sym_3327 f n).submatrix (aux_sym_204 n r) id = P.coeff r • aux_sym_3327 u (aux_sym_272 q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, aux_sym_3327, aux_sym_204, id, h]
  exact coeff_eq_of_poly_lem_52 hP _ _ r.2

theorem poly_coeff_lem_6 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (polyMatrixCoeffDef_3 (X ^ k : K[X]) e e').submatrix (aux_sym_204 e' r') (aux_sym_204 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • polyMatrixCoeffDef_3 (X ^ ((k + r) / q)) (aux_sym_272 q r e)
          (aux_sym_272 q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, polyMatrixCoeffDef_3, aux_sym_204]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact coeff_eq_of_poly_lem_52 (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem poly_coeff_lem_12 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (polyMatrixCoeffDef_3 (expand K q u) e e').submatrix (aux_sym_204 e' r') (aux_sym_204 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • polyMatrixCoeffDef_3 u (aux_sym_272 q r e) (aux_sym_272 q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, polyMatrixCoeffDef_3, aux_sym_204]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact coeff_eq_of_poly_lem_52 (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : AuxStruct302 M}

theorem aux_le_lem_1908 (hq : 0 < q) (h : a.AuxNs387) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (polyMatrixCoeffDef_3 (X ^ k) e e') ≤ a.pull q e' := by
  refine aux_le_lem_3067 hq fun r' r => ?_
  rw [poly_coeff_lem_6 hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine le_of_poly_lem_65 h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (aux_iff_lem_1999 r'.2).2 ?_
    have h1 := (aux_iff_lem_1999 r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine aux_iff_lem_969.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := aux_sym_206.1 hx
    rw [aux_sym_2933]
    exact zero_mem _

theorem aux_lem_23389 (hq : 0 < q) (h : a.AuxNs387) : (a.pull q).AuxNs387 := by
  intro α β e
  have hs : auxDef_4167 α β e = α • polyMatrixCoeffDef_3 (X ^ 1 : K[X]) e (e + 1) + β • polyMatrixCoeffDef_3 (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [auxDef_4167, polyMatrixCoeffDef_3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (le_of_matrix_lem _ _ _).trans (sup_le ?_ ?_) <;>
    exact (aux_le_lem_6595 _ _ _).trans (aux_le_lem_1908 hq h (by omega))

theorem le_of_poly_lem_112 (hq : 0 < q) {u : K[X]} (h : AuxNs809 a u 1) (e : ℕ) :
    (a.pull q (e + q)).aux_sym_254 (polyMatrixCoeffDef_3 (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [aux_eq_lem_641, aux_eq_lem_641]
  refine aux_iff_lem_969.2 fun x hx => (aux_iff_lem_922 _).2 fun r => ?_
  have hx' := (aux_iff_lem_922 _).1 (iff_of_matrix_lem.1 hx) r
  show x ∘ aux_sym_204 e r ∈ (a (aux_sym_272 q r e)).1
  rw [← h.comap_eq _ _ (aux_lem_32506 r.2 e), iff_of_matrix_lem]
  convert hx' using 1
  rw [show aux_sym_47 M.W (polyMatrixCoeffDef_3 (expand K q u) e (e + q)) x ∘ aux_sym_204 (e + q) r =
      aux_sym_47 M.W ((polyMatrixCoeffDef_3 (expand K q u) e (e + q)).submatrix (aux_sym_204 (e + q) r) id) x from rfl,
    sum_eq_of_matrix_lem_18 (aux_bijective_lem_26 hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, poly_coeff_lem_12,
      coeff_X_pow]
    simp
  · intro r'' _ aux_sym_8036
    have hr : (r : ℕ) ≠ r'' := fun h => aux_sym_8036 (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, poly_coeff_lem_12,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem aux_eq_lem_12900 (Λ : AuxNs1460 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.aux_sym_5963, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.aux_sym_5963 α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem aux_ne_zero_lem_1080 (Λ : AuxNs1460 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem aux_lem_18807 (Λ : AuxNs1460 K) (h : a.aux_sym_305) : (a.pull Λ.q).aux_sym_305 := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).AuxNs387 := aux_lem_23389 hq (aux_lem_21086 h)
  refine le_antisymm ?_ (iff_of_matrix_lem_2.1 (hm α β e))
  have hl := poly_le_lem_183 α β
  have hT : polyMatrixCoeffDef_3 ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * auxDef_4167 α β e =
      polyMatrixCoeffDef_3 (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [aux_sym_1805, eq_of_poly_lem_68 (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', aux_eq_lem_12900]
  refine le_trans ?_ (le_of_poly_lem_112 hq (AuxNs809.aux_sym_378 h (aux_ne_zero_lem_1080 Λ hαβ)) e)
  rw [← hT, ← aux_eq_lem_255]
  refine aux_lem_427 _ (iff_of_matrix_lem_2.1 (le_of_poly_lem_65 hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end AuxNs777
end aux_sym_10033
end aux_sym_4249
