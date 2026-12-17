module

public import Proofs.Polynomial.PolyMatrixDetLt5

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

theorem aux_eq_lem_14339 (r i : ℕ) :
    aux_sym_8506 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, aux_sym_8506, Module.Basis.constr_basis]

theorem eq_of_poly_linear_map_lem_7 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem aux_iff_lem_1625 {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem coeff_eq_of_poly_lem_3 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (aux_sym_8506 K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (aux_sym_8506 K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, aux_eq_lem_14339]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), aux_iff_lem_1625 hr, h]
  exact LinearMap.congr_fun key f

theorem aux_lem_29110 {r : ℕ} (hr : r < q) (e : ℕ) : aux_sym_357 K q r e = polyMatrixLinearMapDef (aux_sym_8506 K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (aux_sym_8506 K q r (X ^ (i : ℕ))).coeff j
  rw [coeff_eq_of_poly_lem_3 hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem aux_iff_lem_1439 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem lt_of_poly_lem_5 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (aux_sym_8506 K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (coeff_eq_of_poly_lem_3 hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem eq_of_poly_lem_292 (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    aux_sym_8506 K q r (expand K q a * f) = a * aux_sym_8506 K q r f := by
  have key (k i : ℕ) : aux_sym_8506 K q r (expand K q (X ^ k) * X ^ i) = X ^ k * aux_sym_8506 K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, aux_eq_lem_14339, aux_eq_lem_14339, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, aux_sym_8506 K q r (expand K q b * X ^ i) = b * aux_sym_8506 K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (eq_of_poly_linear_map_lem_7
      (S := aux_sym_8506 K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (aux_sym_8506 K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (eq_of_poly_linear_map_lem_7 (S := aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ aux_sym_8506 K q r) fun i => by simpa using h1 i a) f

theorem linear_map_sum_eq_lem_3 (hq : 0 < q) :
    ∑ r : Fin q, polyLinearMapDef_9 K q r ∘ₗ aux_sym_8506 K q r = LinearMap.id := by
  refine eq_of_poly_linear_map_lem_7 fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, aux_eq_lem_14339, ite_eq_left rfl, eq_of_poly_lem_92, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, aux_eq_lem_14339, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem aux_iff_lem_685 {a : AuxStruct302 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, aux_sym_47 M.W (aux_sym_357 K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).aux_sym_254 (aux_sym_357 K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, AuxStruct26.Sub.eq_of_finset_lem_127, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => AuxStruct26.Sub.iff_of_matrix_lem

theorem sum_of_poly_linear_map_lem (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    polyMatrixLinearMapDef T e e' =
      ∑ r : Fin q, polyMatrixLinearMapDef (T ∘ₗ polyLinearMapDef_9 K q r) ((e + q - 1 - r) / q) e' * aux_sym_357 K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ polyLinearMapDef_9 K q r) ∘ₗ aux_sym_8506 K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (linear_map_sum_eq_lem_3 (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [sum_eq_of_poly_linear_map_lem]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [aux_lem_29110 r.2, eq_of_poly_linear_map_lem_3]
  exact fun i hi => lt_of_poly_lem_5 r.2 (poly_lt_lem_14 hi) fun j hj => (aux_iff_lem_1439 r.2 e j).2 hj

theorem aux_le_lem_3067 (hq : 0 < q) {a : AuxStruct302 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (polyMatrixLinearMapDef (T ∘ₗ polyLinearMapDef_9 K q r) _ e') ≤ B) :
    (a.pull q e).map (polyMatrixLinearMapDef T e e') ≤ B := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [sum_of_poly_linear_map_lem hq, sum_eq_of_finset_lem_37]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [aux_sym_10662]
  exact AuxStruct26.Sub.aux_iff_lem_16.1 (h r r.2) (AuxStruct26.Sub.aux_sym_206.2 ⟨_, aux_iff_lem_685.1 hx r, rfl⟩)

theorem aux_lem_29149 {a : AuxStruct302 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (polyMatrixLinearMapDef (aux_sym_8506 K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => aux_iff_lem_685.2 fun r => ?_
  rw [aux_lem_29110 r.2]
  exact AuxStruct26.Sub.aux_iff_lem_16.1 (h r r.2) (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩)

theorem aux_le_lem_4154 {a b : AuxStruct302 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => AuxStruct26.Sub.aux_lem_427 _ (h r r.2)

private theorem linear_map_le_of_poly_lem (hq : 0 < q) {a : AuxStruct302 M} (h : a.AuxNs387) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (polyMatrixLinearMapDef (aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine aux_le_lem_3067 hq _ fun s hs => ?_
  have hT : (aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ polyLinearMapDef_9 K q s =
      LinearMap.mulLeft K (aux_sym_8506 K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, eq_of_poly_lem_92]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      eq_of_poly_lem_292 hq, mul_comm]
  rw [hT, ← linear_map_eq_of_poly_lem]
  by_cases aux_sym_6589 : aux_sym_8506 K q r (u * X ^ s) = 0
  · rw [aux_sym_6589, show polyMatrixCoeffDef_3 (0 : K[X]) _ _ = 0 by funext i j; simp [polyMatrixCoeffDef_3], AuxStruct26.Sub.matrix_eq_lem_244]
    exact bot_le
  refine le_of_poly_lem_45 h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 aux_sym_6589
  rw [← coeff_natDegree, coeff_eq_of_poly_lem_3 hr] at hc
  have h1 : q * (aux_sym_8506 K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (aux_sym_8506 K q r (u * X ^ s)).natDegree]
  omega

theorem le_of_poly_lem_19 (hq : 0 < q) {a : AuxStruct302 M} (h : a.AuxNs387) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (polyMatrixCoeffDef_3 u e e') ≤ a.pull q e' := by
  refine aux_lem_29149 fun r hr => ?_
  rw [linear_map_eq_of_poly_lem, eq_of_poly_linear_map_lem_6 _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact lt_of_poly_lem le_rfl (poly_lt_lem_14 hi) he]
  exact linear_map_le_of_poly_lem hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def AuxNs867 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem aux_lem_18807 (hq : AuxNs867 K q) {a : AuxStruct302 M} (h : a.aux_sym_305) (hm : a.AuxNs387) : (a.pull q).aux_sym_305 := by
  intro α β e hαβ
  have aux_sym_2439 := hq.1
  have aux_sym_8385 : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact lt_of_poly_lem natDegree_linear_le (poly_lt_lem_14 hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine aux_lem_29149 fun r hr => ?_
    have aux_sym_8036 : (α ^ q, β ^ q) ≠ 0 := by simpa [aux_sym_2439.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ aux_sym_8036, ← AuxStruct26.Sub.iff_of_matrix_lem_7, aux_sym_1805, linear_map_eq_of_poly_lem,
      eq_of_poly_linear_map_lem_6 _ _ _ fun i hi =>
        lt_of_poly_lem_5 hr (poly_lt_lem_14 hi) fun j hj => (aux_iff_lem_1439 hr e j).2 hj]
    have aux_sym_9255 : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ aux_sym_8506 K q r =
        (aux_sym_8506 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel aux_sym_2439, hq.2, eq_of_poly_lem_292 aux_sym_2439]
    rw [aux_sym_9255, ← eq_of_poly_linear_map_lem_6 _ _ _ aux_sym_8385, ← linear_map_eq_of_poly_lem, ← aux_sym_1805]
    refine le_trans (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.iff_of_matrix_lem_7.2 le_rfl))
      (linear_map_le_of_poly_lem aux_sym_2439 hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ aux_sym_2439]
  · rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, aux_sym_1805]
    exact le_of_poly_lem_19 aux_sym_2439 hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem sum_lem_145 (hq : 0 < q) (p : K × K) (e : ℕ) :
    aux_sym_8762 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (aux_sym_8762 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * aux_sym_357 K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (aux_iff_lem_1439 hr e _).2 (by omega)
    have hn := (aux_iff_lem_1439 hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have aux_sym_10280 : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [aux_sym_8762, aux_sym_357, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, aux_sym_10280, E2]
    · refine fun j _ hj' => ?_
      simp only [aux_sym_357]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((aux_iff_lem_1625 hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [aux_sym_357]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((aux_iff_lem_1625 r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem aux_le_lem_3863 (hq : 0 < q) {a : AuxStruct302 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (aux_sym_8762 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (aux_sym_8762 p e) ≤ S := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [sum_lem_145 hq, sum_eq_of_finset_lem_37]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [aux_eq_lem_12521, aux_sym_10662]
  exact Submodule.smul_mem _ _ (AuxStruct26.Sub.aux_iff_lem_16.1 (h _) (AuxStruct26.Sub.aux_sym_206.2 ⟨_, aux_iff_lem_685.1 hx r, rfl⟩))

theorem eq_of_matrix_det_lem_45 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : polyMatrixDef_9 g' 0 ^ q = expand K q (polyMatrixDef_9 g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    aux_sym_140 g' (fun j => A (j / q)) e = AuxStruct302.pull q (aux_sym_140 g A) e := by
  refine le_antisymm (aux_lem_29149 fun r hr => ?_) ?_
  · refine le_of_poly_matrix_lem_2 g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨aux_sym_8506 K q r (polyMatrixDef_9 g' 0 ^ (i % q) * polyMatrixDef_9 g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine lt_of_poly_lem_5 hr (e := e - q * (i / q))
        (lt_of_poly_lem (poly_le_of_matrix_lem_3 g' 0 _) (lt_of_matrix_lem_9 g' hi) ?_) fun j hj => ?_
      · omega
      · have := (aux_iff_lem_1439 hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← eq_of_poly_lem_292 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, aux_decl_33]
  · refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
    suffices aux_sym_47 M.W (polyMatrixLinearMapDef LinearMap.id e e) x ∈ (aux_sym_140 g' (fun j => A (j / q)) e).1 by
      rwa [poly_linear_map_eq_lem (K := K), aux_sym_324] at this
    rw [sum_of_poly_linear_map_lem hq, sum_eq_of_finset_lem_37]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [aux_sym_10662, LinearMap.id_comp]
    refine AuxStruct26.Sub.aux_iff_lem_16.1 (le_of_poly_matrix_lem_2 g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (AuxStruct26.Sub.aux_sym_206.2 ⟨_, aux_iff_lem_685.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (aux_iff_lem_1439 r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have aux_sym_8921 := Nat.mul_le_mul_right q (poly_le_of_matrix_lem_3 g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (polyMatrixDef_9 g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine lt_of_poly_lem (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (lt_of_poly_lem_9 ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [eq_of_poly_lem_92, aux_decl_33, map_mul, map_pow (expand K q) (polyMatrixDef_9 g 0), ← hl, ← pow_mul]
        ring

end AuxNs231
end aux_sym_10033
end aux_sym_4249
