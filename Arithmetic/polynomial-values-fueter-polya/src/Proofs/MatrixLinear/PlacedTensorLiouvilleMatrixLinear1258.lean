module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {q : ℕ}

def matrixLinearDef_1258 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def matrixLinearDef_1204 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem matrix_linear_eq_lem_4526 (r : ℕ) (f : K[X]) : matrixLinearDef_1204 K q r f = X ^ r * expand K q f := rfl

theorem matrix_linear_eq_lem_12132 (r i : ℕ) : matrixLinearDef_1258 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [matrixLinearDef_1258, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem matrix_linear_iff_lem_1144 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem coeff_iff_lem_72 {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeff_eq_lem_38 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (matrixLinearDef_1258 K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ matrixLinearDef_1258 K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, matrix_linear_eq_lem_12132,
      coeff_X_pow, eq_comm (a := q * j + r), coeff_iff_lem_72 hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem coeff_iff_lem_86 {r : ℕ} (hr : r < q) (e : ℕ) : IsCoreArithmeticExistsPred22 K q r e = matrixCoeffDef_4 (matrixLinearDef_1258 K q r) e _ := by
  ext j i
  simp [IsCoreArithmeticExistsPred22, matrixCoeffDef_4, coeff_eq_lem_38 hr, coeff_X_pow, eq_comm]

theorem deg_iff_lem_12 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem deg_lt_lem_18 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (matrixLinearDef_1258 K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff_eq_lem_38 hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem poly_abs_eq_lem_14 (hq : 0 < q) (r : ℕ) (a f : K[X]) : matrixLinearDef_1258 K q r (expand K q a * f) = a * matrixLinearDef_1258 K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ matrixLinearDef_1258 K q r :=
      matrix_linear_iff_lem_1144 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, matrix_linear_eq_lem_12132, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem matrix_linear_iff_of_sum_lem (hq : 0 < q) : ∑ r : Fin q, matrixLinearDef_1204 K q r ∘ₗ matrixLinearDef_1258 K q r = LinearMap.id :=
  matrix_linear_iff_lem_1144 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [matrix_linear_eq_lem_12132, matrix_linear_eq_lem_4526, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, matrix_linear_eq_lem_12132, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem matrix_linear_mem_lem_850 {a : ConvexMeasureNs1988 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction M.W (IsCoreArithmeticExistsPred22 K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K q r e)) r :) h, fun h => ?_⟩
  rw [ConvexMeasureNs1988.pull, ← Finset.inf_univ_eq_iInf]
  exact (CoreArithmeticNs170.Sub.matrix_eq_lem_854 _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem matrix_linear_prop_of_sum_lem (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixCoeffDef_4 T e e' = ∑ r : Fin q, matrixCoeffDef_4 (T ∘ₗ matrixLinearDef_1204 K q r) ((e + q - 1 - r) / q) e' * IsCoreArithmeticExistsPred22 K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ matrixLinearDef_1204 K q r) ∘ₗ matrixLinearDef_1258 K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← matrix_linear_iff_of_sum_lem hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, sum_mem_lem_1248]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_iff_lem_86 r.2, matrix_linear_eq_of_deg_lem _ _ _ fun i hi => deg_lt_lem_18 r.2 (matrix_deg_nat_deg_le_lem hi) fun j => (deg_iff_lem_12 r.2 e j).2]

theorem matrix_linear_le_lem_720 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (matrixCoeffDef_4 (T ∘ₗ matrixLinearDef_1204 K q r) _ e') ≤ B) :
    (a.pull q e).map (matrixCoeffDef_4 T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_linear_prop_of_sum_lem hq, sum_mem_of_matrix_lem_2]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [core_arithmetic_eq_lem_24950]
  exact h r r.2 ⟨_, matrix_linear_mem_lem_850.1 hx r, rfl⟩

theorem matrix_linear_le_lem_2198 {a : ConvexMeasureNs1988 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (matrixCoeffDef_4 (matrixLinearDef_1258 K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [coeff_iff_lem_86 r.2]; exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (h r r.2)

theorem nat_deg_le_lem_108 {a b : ConvexMeasureNs1988 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h r r.2)

theorem matrix_linear_le_of_nat_deg_lem_2 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (matrixCoeffDef_6 u e e') ≤ a.pull q e' := by
  refine matrix_linear_le_lem_2198 fun r hr => ?_
  rw [coeff_deg_sum_lt_lem_2, matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi => deg_lt_of_nat_deg_lem le_rfl (matrix_deg_nat_deg_le_lem hi) he]
  refine matrix_linear_le_lem_720 hq _ fun s hs => ?_
  have op : (matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ matrixLinearDef_1204 K q s =
      LinearMap.mulLeft K (matrixLinearDef_1258 K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, matrix_linear_eq_lem_4526]
    rw [← mul_assoc, mul_comm, poly_abs_eq_lem_14 hq, mul_comm]
  rw [op, ← coeff_deg_sum_lt_lem_2]
  rcases eq_or_ne (matrixLinearDef_1258 K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show matrixCoeffDef_6 (0 : K[X]) _ _ = 0 by ext; simp [matrixCoeffDef_6], matrix_eq_zero_lem_84]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine matrix_linear_le_of_nat_deg_lem_4 h ?_
  have h₁ : q * n + s < e := (deg_iff_lem_12 hs e n).1 (by omega)
  have h₂ : q * (matrixLinearDef_1258 K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff_eq_lem_38 hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (deg_iff_lem_12 hr e' (n + (matrixLinearDef_1258 K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def ArtinGaloisNs288 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem nat_deg_ne_zero_lem_30 (hq : ArtinGaloisNs288 K q) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) (hm : a.ConvexMeasureNs82) : (a.pull q).IsSaturated := by
  intro α β e coeff_ne_zero_of_val_lem
  rw [matrix_coeff_eq_lem_4]
  refine le_antisymm (matrix_linear_le_lem_2198 fun r hr => ?_)
    (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (matrix_linear_le_of_nat_deg_lem_2 hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, matrix_coeff_eq_lem_4, coeff_deg_sum_lt_lem_2 (C (α ^ q) * X + C (β ^ q)), idx,
    matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi => deg_lt_lem_18 hr (matrix_deg_nat_deg_le_lem hi) fun j => (deg_iff_lem_12 hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ matrixLinearDef_1258 K q r =
      matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, poly_abs_eq_lem_14 hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have deg_tot_deg_le_lem_6 := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi => deg_lt_of_nat_deg_lem le_rfl (matrix_deg_nat_deg_le_lem hi) (show _ ≤ e + q by omega), ← coeff_deg_sum_lt_lem_2,
    ← matrix_linear_eq_of_nat_deg_lem_4 _ _ (e' := e + 1) _ (by omega), ← coeff_iff_lem_86 hr, CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K q r (e + q))) ⟨r, hr⟩)
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 le_rfl)).trans (matrix_linear_le_of_nat_deg_lem_2 hq.1 hm (by omega))

theorem matrix_linear_le_lem_892 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (matrixDef_770 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (matrixDef_770 p e) ≤ S := by
  have : matrixDef_770 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (matrixDef_770 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * IsCoreArithmeticExistsPred22 K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (deg_iff_lem_12 hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (deg_iff_lem_12 hr e (i / q + n)).1 (by omega)
      simp only [matrixDef_770, IsCoreArithmeticExistsPred22, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [IsCoreArithmeticExistsPred22, ite_eq_right fun h' => h (Fin.ext ((coeff_iff_lem_72 hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [IsCoreArithmeticExistsPred22, ite_eq_right fun h' => h (Fin.ext ((coeff_iff_lem_72 r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, sum_mem_of_matrix_lem_2]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_24950]
  exact Submodule.smul_mem _ _ (h _ ⟨_, matrix_linear_mem_lem_850.1 hx r, rfl⟩)

theorem matrix_linear_eq_of_matrix_det_lem_82 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : matrixMatrixDef_274 g' 0 ^ q = expand K q (matrixMatrixDef_274 g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    complex_analytic_mem_lem g' (fun j => A (j / q)) e = ConvexMeasureNs1988.pull q (complex_analytic_mem_lem g A) e := by
  refine le_antisymm (matrix_linear_le_lem_2198 fun r hr => ?_) ?_
  · refine matrix_linear_le_of_matrix_det_lem_34 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨matrixLinearDef_1258 K q r (matrixMatrixDef_274 g' 0 ^ (i % q) * matrixMatrixDef_274 g' 1 ^ (e - 1 - i)),
      deg_lt_lem_18 hr (deg_lt_of_nat_deg_lem (matrix_nat_deg_le_lem_4 g' 0 _) (deg_lt_of_matrix_lem_2 g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (deg_iff_lem_12 hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← poly_abs_eq_lem_14 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', matrix_linear_eq_of_mvpoly_poly_lem]
  · rw [← CoreArithmeticNs170.Sub.matrix_eq_lem (ConvexMeasureNs1988.pull q (complex_analytic_mem_lem g A) e), ← matrix_coeff_sum_mem_lem]
    refine matrix_linear_le_lem_720 hq _ fun r hr => ?_
    refine matrix_linear_le_of_matrix_det_lem_34 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (matrixMatrixDef_274 g 1 ^ ((e + q - 1 - r) / q - 1 - i)), deg_nat_deg_ne_zero_lem ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (deg_iff_lem_12 hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (matrix_nat_deg_le_lem_4 g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, matrix_linear_eq_lem_4526, matrix_linear_eq_of_mvpoly_poly_lem, map_mul, map_pow, ← hl, pow_mul]
      ring

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
