module

public import Proofs.Polynomial.PolyMatrixDetLt

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs231
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {q : ℕ}

def aux_sym_8506 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def polyLinearMapDef_9 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem eq_of_poly_lem_92 (r : ℕ) (f : K[X]) : polyLinearMapDef_9 K q r f = X ^ r * expand K q f := rfl

theorem aux_eq_lem_14339 (r i : ℕ) : aux_sym_8506 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [aux_sym_8506, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem eq_of_poly_linear_map_lem_7 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem aux_iff_lem_1625 {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeff_eq_of_poly_lem_3 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (aux_sym_8506 K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ aux_sym_8506 K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, aux_eq_lem_14339,
      coeff_X_pow, eq_comm (a := q * j + r), aux_iff_lem_1625 hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem aux_lem_29110 {r : ℕ} (hr : r < q) (e : ℕ) : aux_sym_357 K q r e = polyMatrixLinearMapDef (aux_sym_8506 K q r) e _ := by
  ext j i
  simp [aux_sym_357, polyMatrixLinearMapDef, coeff_eq_of_poly_lem_3 hr, coeff_X_pow, eq_comm]

theorem aux_iff_lem_1439 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem lt_of_poly_lem_5 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (aux_sym_8506 K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff_eq_of_poly_lem_3 hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem eq_of_poly_lem_292 (hq : 0 < q) (r : ℕ) (a f : K[X]) : aux_sym_8506 K q r (expand K q a * f) = a * aux_sym_8506 K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ aux_sym_8506 K q r :=
      eq_of_poly_linear_map_lem_7 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, aux_eq_lem_14339, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem linear_map_sum_eq_lem_3 (hq : 0 < q) : ∑ r : Fin q, polyLinearMapDef_9 K q r ∘ₗ aux_sym_8506 K q r = LinearMap.id :=
  eq_of_poly_linear_map_lem_7 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [aux_eq_lem_14339, eq_of_poly_lem_92, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, aux_eq_lem_14339, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem aux_iff_lem_685 {a : AuxStruct302 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, aux_sym_47 M.W (aux_sym_357 K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).aux_sym_254 (aux_sym_357 K q r e)) r :) h, fun h => ?_⟩
  rw [AuxStruct302.pull, ← Finset.inf_univ_eq_iInf]
  exact (AuxStruct26.Sub.eq_of_finset_lem_127 _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem sum_of_poly_linear_map_lem (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    polyMatrixLinearMapDef T e e' = ∑ r : Fin q, polyMatrixLinearMapDef (T ∘ₗ polyLinearMapDef_9 K q r) ((e + q - 1 - r) / q) e' * aux_sym_357 K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ polyLinearMapDef_9 K q r) ∘ₗ aux_sym_8506 K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← linear_map_sum_eq_lem_3 hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, sum_eq_of_poly_linear_map_lem]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [aux_lem_29110 r.2, eq_of_poly_linear_map_lem_3 _ _ _ fun i hi => lt_of_poly_lem_5 r.2 (poly_lt_lem_14 hi) fun j => (aux_iff_lem_1439 r.2 e j).2]

theorem aux_le_lem_3067 (hq : 0 < q) {a : AuxStruct302 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (polyMatrixLinearMapDef (T ∘ₗ polyLinearMapDef_9 K q r) _ e') ≤ B) :
    (a.pull q e).map (polyMatrixLinearMapDef T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum_of_poly_linear_map_lem hq, sum_eq_of_finset_lem_37]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [aux_sym_10662]
  exact h r r.2 ⟨_, aux_iff_lem_685.1 hx r, rfl⟩

theorem aux_lem_29149 {a : AuxStruct302 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (polyMatrixLinearMapDef (aux_sym_8506 K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [aux_lem_29110 r.2]; exact AuxStruct26.Sub.iff_of_matrix_lem_7.1 (h r r.2)

theorem aux_le_lem_4154 {a b : AuxStruct302 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => AuxStruct26.Sub.aux_lem_427 _ (h r r.2)

theorem le_of_poly_lem_19 (hq : 0 < q) {a : AuxStruct302 M} (h : a.AuxNs387) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (polyMatrixCoeffDef_3 u e e') ≤ a.pull q e' := by
  refine aux_lem_29149 fun r hr => ?_
  rw [linear_map_eq_of_poly_lem, eq_of_poly_linear_map_lem_6 _ _ _ fun i hi => lt_of_poly_lem le_rfl (poly_lt_lem_14 hi) he]
  refine aux_le_lem_3067 hq _ fun s hs => ?_
  have op : (aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ polyLinearMapDef_9 K q s =
      LinearMap.mulLeft K (aux_sym_8506 K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, eq_of_poly_lem_92]
    rw [← mul_assoc, mul_comm, eq_of_poly_lem_292 hq, mul_comm]
  rw [op, ← linear_map_eq_of_poly_lem]
  rcases eq_or_ne (aux_sym_8506 K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show polyMatrixCoeffDef_3 (0 : K[X]) _ _ = 0 by ext; simp [polyMatrixCoeffDef_3], aux_sym_2933]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine le_of_poly_lem_45 h ?_
  have h₁ : q * n + s < e := (aux_iff_lem_1439 hs e n).1 (by omega)
  have h₂ : q * (aux_sym_8506 K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff_eq_of_poly_lem_3 hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (aux_iff_lem_1439 hr e' (n + (aux_sym_8506 K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def AuxNs867 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem aux_lem_18807 (hq : AuxNs867 K q) {a : AuxStruct302 M} (h : a.aux_sym_305) (hm : a.AuxNs387) : (a.pull q).aux_sym_305 := by
  intro α β e aux_sym_8036
  rw [aux_sym_1805]
  refine le_antisymm (aux_lem_29149 fun r hr => ?_)
    (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (le_of_poly_lem_19 hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => aux_sym_8036 (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← AuxStruct26.Sub.iff_of_matrix_lem_7, aux_sym_1805, linear_map_eq_of_poly_lem (C (α ^ q) * X + C (β ^ q)), idx,
    eq_of_poly_linear_map_lem_6 _ _ _ fun i hi => lt_of_poly_lem_5 hr (poly_lt_lem_14 hi) fun j => (aux_iff_lem_1439 hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ aux_sym_8506 K q r =
      aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, eq_of_poly_lem_292 hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have aux_sym_10888 := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← eq_of_poly_linear_map_lem_6 _ _ _ fun i hi => lt_of_poly_lem le_rfl (poly_lt_lem_14 hi) (show _ ≤ e + q by omega), ← linear_map_eq_of_poly_lem,
    ← eq_of_poly_lem_9 _ _ (e' := e + 1) _ (by omega), ← aux_lem_29110 hr, AuxStruct26.Sub.iff_of_matrix_lem_7]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).aux_sym_254 (aux_sym_357 K q r (e + q))) ⟨r, hr⟩)
  exact (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.iff_of_matrix_lem_7.2 le_rfl)).trans (le_of_poly_lem_19 hq.1 hm (by omega))

theorem aux_le_lem_3863 (hq : 0 < q) {a : AuxStruct302 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (aux_sym_8762 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (aux_sym_8762 p e) ≤ S := by
  have : aux_sym_8762 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (aux_sym_8762 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * aux_sym_357 K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (aux_iff_lem_1439 hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (aux_iff_lem_1439 hr e (i / q + n)).1 (by omega)
      simp only [aux_sym_8762, aux_sym_357, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [aux_sym_357, ite_eq_right fun h' => h (Fin.ext ((aux_iff_lem_1625 hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [aux_sym_357, ite_eq_right fun h' => h (Fin.ext ((aux_iff_lem_1625 r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, sum_eq_of_finset_lem_37]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [aux_eq_lem_12521, aux_sym_10662]
  exact Submodule.smul_mem _ _ (h _ ⟨_, aux_iff_lem_685.1 hx r, rfl⟩)

theorem eq_of_matrix_det_lem_45 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : polyMatrixDef_9 g' 0 ^ q = expand K q (polyMatrixDef_9 g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    aux_sym_140 g' (fun j => A (j / q)) e = AuxStruct302.pull q (aux_sym_140 g A) e := by
  refine le_antisymm (aux_lem_29149 fun r hr => ?_) ?_
  · refine le_of_poly_matrix_lem_2 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨aux_sym_8506 K q r (polyMatrixDef_9 g' 0 ^ (i % q) * polyMatrixDef_9 g' 1 ^ (e - 1 - i)),
      lt_of_poly_lem_5 hr (lt_of_poly_lem (poly_le_of_matrix_lem_3 g' 0 _) (lt_of_matrix_lem_9 g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (aux_iff_lem_1439 hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← eq_of_poly_lem_292 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', aux_decl_33]
  · rw [← AuxStruct26.Sub.aux_lem_78 (AuxStruct302.pull q (aux_sym_140 g A) e), ← poly_linear_map_eq_lem]
    refine aux_le_lem_3067 hq _ fun r hr => ?_
    refine le_of_poly_matrix_lem_2 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (polyMatrixDef_9 g 1 ^ ((e + q - 1 - r) / q - 1 - i)), lt_of_poly_lem_9 ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (aux_iff_lem_1439 hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (poly_le_of_matrix_lem_3 g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, eq_of_poly_lem_92, aux_decl_33, map_mul, map_pow, ← hl, pow_mul]
      ring

end AuxNs231
end aux_sym_10033
end aux_sym_4249
