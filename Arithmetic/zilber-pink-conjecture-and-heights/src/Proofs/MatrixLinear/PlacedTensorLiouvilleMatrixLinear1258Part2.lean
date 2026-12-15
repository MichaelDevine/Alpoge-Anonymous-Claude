module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg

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

theorem matrix_linear_eq_lem_12132 (r i : ℕ) :
    matrixLinearDef_1258 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, matrixLinearDef_1258, Module.Basis.constr_basis]

theorem matrix_linear_iff_lem_1144 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem coeff_iff_lem_72 {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem coeff_eq_lem_38 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (matrixLinearDef_1258 K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (matrixLinearDef_1258 K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, matrix_linear_eq_lem_12132]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), coeff_iff_lem_72 hr, h]
  exact LinearMap.congr_fun key f

theorem coeff_iff_lem_86 {r : ℕ} (hr : r < q) (e : ℕ) : IsCoreArithmeticExistsPred22 K q r e = matrixCoeffDef_4 (matrixLinearDef_1258 K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (matrixLinearDef_1258 K q r (X ^ (i : ℕ))).coeff j
  rw [coeff_eq_lem_38 hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem deg_iff_lem_12 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem deg_lt_lem_18 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (matrixLinearDef_1258 K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (coeff_eq_lem_38 hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem poly_abs_eq_lem_14 (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    matrixLinearDef_1258 K q r (expand K q a * f) = a * matrixLinearDef_1258 K q r f := by
  have key (k i : ℕ) : matrixLinearDef_1258 K q r (expand K q (X ^ k) * X ^ i) = X ^ k * matrixLinearDef_1258 K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, matrix_linear_eq_lem_12132, matrix_linear_eq_lem_12132, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, matrixLinearDef_1258 K q r (expand K q b * X ^ i) = b * matrixLinearDef_1258 K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (matrix_linear_iff_lem_1144
      (S := matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (matrixLinearDef_1258 K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (matrix_linear_iff_lem_1144 (S := matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ matrixLinearDef_1258 K q r) fun i => by simpa using h1 i a) f

theorem matrix_linear_iff_of_sum_lem (hq : 0 < q) :
    ∑ r : Fin q, matrixLinearDef_1204 K q r ∘ₗ matrixLinearDef_1258 K q r = LinearMap.id := by
  refine matrix_linear_iff_lem_1144 fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, matrix_linear_eq_lem_12132, ite_eq_left rfl, matrix_linear_eq_lem_4526, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, matrix_linear_eq_lem_12132, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem matrix_linear_mem_lem_850 {a : ConvexMeasureNs1988 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction M.W (IsCoreArithmeticExistsPred22 K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Sub.matrix_eq_lem_854, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem

theorem matrix_linear_prop_of_sum_lem (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixCoeffDef_4 T e e' =
      ∑ r : Fin q, matrixCoeffDef_4 (T ∘ₗ matrixLinearDef_1204 K q r) ((e + q - 1 - r) / q) e' * IsCoreArithmeticExistsPred22 K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ matrixLinearDef_1204 K q r) ∘ₗ matrixLinearDef_1258 K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (matrix_linear_iff_of_sum_lem (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [sum_mem_lem_1248]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_iff_lem_86 r.2, matrix_linear_eq_of_deg_lem]
  exact fun i hi => deg_lt_lem_18 r.2 (matrix_deg_nat_deg_le_lem hi) fun j hj => (deg_iff_lem_12 r.2 e j).2 hj

theorem matrix_linear_le_lem_720 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (matrixCoeffDef_4 (T ∘ₗ matrixLinearDef_1204 K q r) _ e') ≤ B) :
    (a.pull q e).map (matrixCoeffDef_4 T e e') ≤ B := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [matrix_linear_prop_of_sum_lem hq, sum_mem_of_matrix_lem_2]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [core_arithmetic_eq_lem_24950]
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (h r r.2) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, matrix_linear_mem_lem_850.1 hx r, rfl⟩)

theorem matrix_linear_le_lem_2198 {a : ConvexMeasureNs1988 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (matrixCoeffDef_4 (matrixLinearDef_1258 K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => matrix_linear_mem_lem_850.2 fun r => ?_
  rw [coeff_iff_lem_86 r.2]
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (h r r.2) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩)

theorem nat_deg_le_lem_108 {a b : ConvexMeasureNs1988 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h r r.2)

private theorem matrix_linear_le_of_nat_deg_lem_6 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (matrixCoeffDef_4 (matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine matrix_linear_le_lem_720 hq _ fun s hs => ?_
  have hT : (matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ matrixLinearDef_1204 K q s =
      LinearMap.mulLeft K (matrixLinearDef_1258 K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, matrix_linear_eq_lem_4526]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      poly_abs_eq_lem_14 hq, mul_comm]
  rw [hT, ← coeff_deg_sum_lt_lem_2]
  by_cases core_arithmetic_eq_lem_15176 : matrixLinearDef_1258 K q r (u * X ^ s) = 0
  · rw [core_arithmetic_eq_lem_15176, show matrixCoeffDef_6 (0 : K[X]) _ _ = 0 by funext i j; simp [matrixCoeffDef_6], CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
    exact bot_le
  refine matrix_linear_le_of_nat_deg_lem_4 h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 core_arithmetic_eq_lem_15176
  rw [← coeff_natDegree, coeff_eq_lem_38 hr] at hc
  have h1 : q * (matrixLinearDef_1258 K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (matrixLinearDef_1258 K q r (u * X ^ s)).natDegree]
  omega

theorem matrix_linear_le_of_nat_deg_lem_2 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (matrixCoeffDef_6 u e e') ≤ a.pull q e' := by
  refine matrix_linear_le_lem_2198 fun r hr => ?_
  rw [coeff_deg_sum_lt_lem_2, matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact deg_lt_of_nat_deg_lem le_rfl (matrix_deg_nat_deg_le_lem hi) he]
  exact matrix_linear_le_of_nat_deg_lem_6 hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def ArtinGaloisNs288 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem nat_deg_ne_zero_lem_30 (hq : ArtinGaloisNs288 K q) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) (hm : a.ConvexMeasureNs82) : (a.pull q).IsSaturated := by
  intro α β e hαβ
  have polynomial_rings_eq_lem_1442 := hq.1
  have matrixLinearDef_1242 : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact deg_lt_of_nat_deg_lem natDegree_linear_le (matrix_deg_nat_deg_le_lem hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine matrix_linear_le_lem_2198 fun r hr => ?_
    have coeff_ne_zero_of_val_lem : (α ^ q, β ^ q) ≠ 0 := by simpa [polynomial_rings_eq_lem_1442.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ coeff_ne_zero_of_val_lem, ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, matrix_coeff_eq_lem_4, coeff_deg_sum_lt_lem_2,
      matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi =>
        deg_lt_lem_18 hr (matrix_deg_nat_deg_le_lem hi) fun j hj => (deg_iff_lem_12 hr e j).2 hj]
    have complex_analytic_eq_lem_858 : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ matrixLinearDef_1258 K q r =
        (matrixLinearDef_1258 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel polynomial_rings_eq_lem_1442, hq.2, poly_abs_eq_lem_14 polynomial_rings_eq_lem_1442]
    rw [complex_analytic_eq_lem_858, ← matrix_linear_eq_of_deg_lem_8 _ _ _ matrixLinearDef_1242, ← coeff_deg_sum_lt_lem_2, ← matrix_coeff_eq_lem_4]
    refine le_trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 le_rfl))
      (matrix_linear_le_of_nat_deg_lem_6 polynomial_rings_eq_lem_1442 hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ polynomial_rings_eq_lem_1442]
  · rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, matrix_coeff_eq_lem_4]
    exact matrix_linear_le_of_nat_deg_lem_2 polynomial_rings_eq_lem_1442 hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem core_arithmetic_prop_of_sum_lem_88 (hq : 0 < q) (p : K × K) (e : ℕ) :
    matrixDef_770 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (matrixDef_770 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * IsCoreArithmeticExistsPred22 K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (deg_iff_lem_12 hr e _).2 (by omega)
    have hn := (deg_iff_lem_12 hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have CoreArithmeticNs3744 : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [matrixDef_770, IsCoreArithmeticExistsPred22, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, CoreArithmeticNs3744, E2]
    · refine fun j _ hj' => ?_
      simp only [IsCoreArithmeticExistsPred22]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((coeff_iff_lem_72 hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [IsCoreArithmeticExistsPred22]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((coeff_iff_lem_72 r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem matrix_linear_le_lem_892 (hq : 0 < q) {a : ConvexMeasureNs1988 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (matrixDef_770 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (matrixDef_770 p e) ≤ S := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [core_arithmetic_prop_of_sum_lem_88 hq, sum_mem_of_matrix_lem_2]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_24950]
  exact Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (h _) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, matrix_linear_mem_lem_850.1 hx r, rfl⟩))

theorem matrix_linear_eq_of_matrix_det_lem_82 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : matrixMatrixDef_274 g' 0 ^ q = expand K q (matrixMatrixDef_274 g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    complex_analytic_mem_lem g' (fun j => A (j / q)) e = ConvexMeasureNs1988.pull q (complex_analytic_mem_lem g A) e := by
  refine le_antisymm (matrix_linear_le_lem_2198 fun r hr => ?_) ?_
  · refine matrix_linear_le_of_matrix_det_lem_34 g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨matrixLinearDef_1258 K q r (matrixMatrixDef_274 g' 0 ^ (i % q) * matrixMatrixDef_274 g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine deg_lt_lem_18 hr (e := e - q * (i / q))
        (deg_lt_of_nat_deg_lem (matrix_nat_deg_le_lem_4 g' 0 _) (deg_lt_of_matrix_lem_2 g' hi) ?_) fun j hj => ?_
      · omega
      · have := (deg_iff_lem_12 hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← poly_abs_eq_lem_14 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, matrix_linear_eq_of_mvpoly_poly_lem]
  · refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
    suffices arithmeticAction M.W (matrixCoeffDef_4 LinearMap.id e e) x ∈ (complex_analytic_mem_lem g' (fun j => A (j / q)) e).1 by
      rwa [matrix_coeff_sum_mem_lem (K := K), core_arithmetic_eq_lem_248] at this
    rw [matrix_linear_prop_of_sum_lem hq, sum_mem_of_matrix_lem_2]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [core_arithmetic_eq_lem_24950, LinearMap.id_comp]
    refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (matrix_linear_le_of_matrix_det_lem_34 g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, matrix_linear_mem_lem_850.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (deg_iff_lem_12 r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have IsPolyCoeffNatDegLePred6 := Nat.mul_le_mul_right q (matrix_nat_deg_le_lem_4 g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (matrixMatrixDef_274 g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine deg_lt_of_nat_deg_lem (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (deg_nat_deg_ne_zero_lem ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [matrix_linear_eq_lem_4526, matrix_linear_eq_of_mvpoly_poly_lem, map_mul, map_pow (expand K q) (matrixMatrixDef_274 g 0), ← hl, ← pow_mul]
        ring

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
