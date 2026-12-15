import Proofs.ComplexAnalytic.PMatrixLinearNs774

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g : ℕ}

namespace CoreArithmeticNs226
variable {ν : Type} {φ : ν → complexAnalyticDef_90 g → ℂ} {b b' : ℕ} {f f' : complexAnalyticDef_90 g → ℂ}
theorem const (z : ℂ) : CoreArithmeticNs226 φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem polynomialRingsDef_42 (a : ν) : CoreArithmeticNs226 φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : CoreArithmeticNs226 φ b f) (hb : b ≤ b' := by norm_num) : CoreArithmeticNs226 φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : CoreArithmeticNs226 φ b f) (e : ∀ v ∈ ConvexMeasureNs1340 g, f' v = f v) : CoreArithmeticNs226 φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v core_arithmetic_eq_lem_15176 => (e v core_arithmetic_eq_lem_15176).trans (h2 v core_arithmetic_eq_lem_15176)⟩
theorem add (h : CoreArithmeticNs226 φ b f) (h' : CoreArithmeticNs226 φ b f') : CoreArithmeticNs226 φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v core_arithmetic_eq_lem_15176 => by rw [map_add, ← h2 v core_arithmetic_eq_lem_15176, ← h4 v core_arithmetic_eq_lem_15176]⟩
theorem mul (h : CoreArithmeticNs226 φ b f) (h' : CoreArithmeticNs226 φ b' f') : CoreArithmeticNs226 φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v core_arithmetic_eq_lem_15176 => by rw [map_mul, ← h2 v core_arithmetic_eq_lem_15176, ← h4 v core_arithmetic_eq_lem_15176]⟩
theorem matrix_det_eq_zero_lem_2 (z : ℂ) (h : CoreArithmeticNs226 φ b f) : CoreArithmeticNs226 φ b fun v => z * f v := ((const z : CoreArithmeticNs226 φ 0 _).mul h).mono (by omega)
theorem mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs226 φ b f) : CoreArithmeticNs226 φ b fun v => -f v := (h.matrix_det_eq_zero_lem_2 (-1)).congr fun _ _ => by ring
theorem core_arithmetic_prop_lem_12 (h : CoreArithmeticNs226 φ b f) (h' : CoreArithmeticNs226 φ b f') : CoreArithmeticNs226 φ b fun v => f v - f' v := (h.add h'.mvpoly_poly_eq_lem_14).congr fun _ _ => by ring
theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {F : ι → complexAnalyticDef_90 g → ℂ} (h : ∀ i, CoreArithmeticNs226 φ b (F i)) : CoreArithmeticNs226 φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {F : ι → complexAnalyticDef_90 g → ℂ} (h : ∀ i, CoreArithmeticNs226 φ b (F i)) :
    CoreArithmeticNs226 φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : complexAnalyticDef_90 g → Matrix n n ℂ} (h : ∀ i j, CoreArithmeticNs226 φ b fun v => A v i j) :
    CoreArithmeticNs226 φ (Fintype.card n * b) fun v => (A v).det :=
  (core_arithmetic_prop_lem_8 Finset.univ fun σ : Equiv.Perm n => (sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i => h (σ i) i).matrix_det_eq_zero_lem_2 ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → complexAnalyticDef_90 g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : CoreArithmeticNs226 φ b f) : CoreArithmeticNs226 φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v core_arithmetic_eq_lem_15176 => by
    rw [h2 v core_arithmetic_eq_lem_15176, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end CoreArithmeticNs226

namespace P
def combinatoricsGraphDef_604 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (g : ℕ) : Subalgebra ℂ (MatrixLinearNs774 g → ℂ) where
  carrier := {F | ConvexMeasureDynNs F}
  mul_mem' a b := ((core_arithmetic_iff_lem_726 g).2.2.1 _ _ a b).2
  add_mem' a b := ((core_arithmetic_iff_lem_726 g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (core_arithmetic_iff_lem_726 g).1 z
section
variable (core_arithmetic_iff_lem_726 : IsConvexLtPred)
include core_arithmetic_iff_lem_726
theorem combinatorics_graph_eq_lem_4928 (z : ℂ) : ConvexMeasureDynNs fun _ : MatrixLinearNs774 g => z := (core_arithmetic_iff_lem_726 g).1 z
theorem combinatorics_graph_eq_lem_4232 : ConvexMeasureDynNs (1 : MatrixLinearNs774 g → ℂ) := (core_arithmetic_iff_lem_726 g).1 1
theorem combinatorics_graph_eq_lem_1172 (w : MatrixLinearNs774 g) : ConvexMeasureDynNs fun u => u ⬝ᵥ w := ((core_arithmetic_iff_lem_726 g).2.1 w).1
theorem combinatorics_graph_eq_lem_3748 (w : MatrixLinearNs774 g) : ConvexMeasureDynNs (complexAnalyticDef_58 w) := ((core_arithmetic_iff_lem_726 g).2.1 w).2
theorem combinatorics_graph_eq_lem_370 (i : Fin g) : ConvexMeasureDynNs fun u : MatrixLinearNs774 g => u i := by simpa using combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 (Pi.single i 1)
theorem combinatorics_graph_eq_lem_4396 {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : ConvexMeasureDynNs fun u => F u * F' u := (combinatoricsGraphDef_604 core_arithmetic_iff_lem_726 g).mul_mem h h'
theorem combinatorics_graph_eq_lem_3012 {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : ConvexMeasureDynNs fun u => F u + F' u := (combinatoricsGraphDef_604 core_arithmetic_iff_lem_726 g).add_mem h h'
theorem combinatorics_graph_eq_lem_5612 {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : ConvexMeasureDynNs fun u => F u - F' u := (combinatoricsGraphDef_604 core_arithmetic_iff_lem_726 g).sub_mem h h'
theorem sum_mem_lem_146 {F : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (k : ℕ) : ConvexMeasureDynNs fun u => F u ^ k := (combinatoricsGraphDef_604 core_arithmetic_iff_lem_726 g).pow_mem h k
theorem sum_mem_lem_1500 {ι : Type} (s : Finset ι) {F : ι → MatrixLinearNs774 g → ℂ} (h : ∀ i, ConvexMeasureDynNs (F i)) : ConvexMeasureDynNs fun u => ∑ i ∈ s, F i u := by
  have : ConvexMeasureDynNs (∑ i ∈ s, F i) := (combinatoricsGraphDef_604 core_arithmetic_iff_lem_726 g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem combinatorics_graph_mem_lem_26 (M : ℕ) (v : complexAnalyticDef_90 g) (i : Fin g) : ConvexMeasureDynNs (complexAnalyticDef_140 M v i) := combinatorics_graph_eq_lem_1172 core_arithmetic_iff_lem_726 fun j => (complexAnalyticDef_78 M v)⁻¹ j i
theorem combinatorics_graph_mem_lem_242 {v : complexAnalyticDef_90 g} (h : v ∈ ConvexMeasureNs1340 g) : v ∈ ArtinGaloisNs2080 g := (core_arithmetic_iff_lem_726 g).2.2.2.1 h
theorem combinatorics_graph_eq_lem_1808 (M : ℕ) (c : MatrixLinearNs1568 g M) : CombinatoricsGraphNs120 (sumDef_210 M c) := ((core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.2 M c 0).1
theorem combinatorics_graph_lt_lem_464 {M : ℕ} (hM : MatrixLinearNs1324 g M) (k : Fin g → ℤ) (c : artinGaloisDef_1040 g → ℕ) : CombinatoricsGraphNs120 (CoreArithmeticNs1748 M k c) :=
  (core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (MatrixLinearNs774 g → ℂ) → complexAnalyticDef_90 g → ℂ} (hμ : CombinatoricsGraphNs120 μ) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g)
include hμ
omit core_arithmetic_iff_lem_726 in
theorem CombinatoricsGraphNs120.matrix_det_eq_zero_lem_2 (z : ℂ) (F : MatrixLinearNs774 g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include core_arithmetic_eq_lem_15176
omit core_arithmetic_iff_lem_726 in
theorem CombinatoricsGraphNs120.add' {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v core_arithmetic_eq_lem_15176
theorem CombinatoricsGraphNs120.sub' {F F' : MatrixLinearNs774 g → ℂ} (h : ConvexMeasureDynNs F) (h' : ConvexMeasureDynNs F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_5612 core_arithmetic_iff_lem_726 h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem CombinatoricsGraphNs120.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → MatrixLinearNs774 g → ℂ} (h : ∀ i, ConvexMeasureDynNs (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.matrix_det_eq_zero_lem_2 (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' core_arithmetic_eq_lem_15176 (combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (h a)) (sum_mem_lem_1500 core_arithmetic_iff_lem_726 s fun i => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 (combinatorics_graph_eq_lem_4928 core_arithmetic_iff_lem_726 _) (h i)), ih, hμ.matrix_det_eq_zero_lem_2]
end

theorem combinatorics_graph_eq_lem_4488 (M : ℕ) (v : complexAnalyticDef_90 g) (i j : Fin g) : complexAnalyticDef_2 M v j i = complexAnalyticDef_2 M v i j := by
  have h : (complexAnalyticDef_6 M v)ᵀ = complexAnalyticDef_6 M v := by ext i j; simp [complexAnalyticDef_6, mul_comm]
  have : (complexAnalyticDef_2 M v)ᵀ = complexAnalyticDef_2 M v := by simp [complexAnalyticDef_2, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def CoreArithmeticNs812 (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem combinatorics_graph_prop_lem_2 {G G' : ℕ → ℂ → ℂ} (h : CoreArithmeticNs812 G 3) (h' : CoreArithmeticNs812 G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem sum_eq_of_has_deriv_lem {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem sum_eq_lem_20 {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : CoreArithmeticNs812 a 4)
    (hb : CoreArithmeticNs812 b 4) (hG : ∀ d, CoreArithmeticNs812 (G d) 3) (hG' : ∀ d, CoreArithmeticNs812 (G' d) 3) (matrix_linear_eq_lem_4104 : b 0 0 = 1) (polynomial_rings_eq_lem_4406 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have polynomialRingsDef_1182 := fun s => sum_eq_of_has_deriv_lem (sum_eq_of_has_deriv_lem (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => combinatorics_graph_prop_lem_2 (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 1 0 s (-1) t).fun_add ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have ConvexMeasureNs1902 : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [matrix_linear_eq_lem_4104] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have CoreArithmeticNs820 := sum_eq_of_has_deriv_lem (sum_eq_of_has_deriv_lem ConvexMeasureNs1902 (A 0 (by norm_num)) fun d t => combinatorics_graph_prop_lem_2 (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 1 0 0 1 t).fun_add ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := polynomialRingsDef_1182 s
    have h2 := CoreArithmeticNs820 s
    simp only [zero_add, one_add_one_eq_two, polynomial_rings_eq_lem_4406, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have IsMvpolyPolyIdealExistsPred44 := sum_eq_of_has_deriv_lem O (A 2 (by norm_num)) fun d t => combinatorics_graph_prop_lem_2 (hG d) (hG' d) 1 1 0 1 t
  have ConvexMeasureNs388 := sum_eq_of_has_deriv_lem IsMvpolyPolyIdealExistsPred44 (A 3 (by norm_num))
    (fun d t => ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 2 1 0 1 t).fun_add ((combinatorics_graph_prop_lem_2 (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using IsMvpolyPolyIdealExistsPred44 0, ConvexMeasureNs388.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def card_abs_prod_le_lem (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem CoreArithmeticNs812.card_abs_prod_le_lem {a b : ℕ → ℂ → ℂ} (ha : CoreArithmeticNs812 a 4) (hb : CoreArithmeticNs812 b 4) : CoreArithmeticNs812 (card_abs_prod_le_lem a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.card_abs_prod_le_lem]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.card_abs_prod_le_lem]; ring

def absDef_14 (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem CoreArithmeticNs812.absDef_14 (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : CoreArithmeticNs812 (absDef_14 h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have core_arithmetic_le_lem_5742 := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have core_arithmetic_le_lem_5916 := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.absDef_14]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.absDef_14]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (core_arithmetic_le_lem_5742.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.absDef_14]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((core_arithmetic_le_lem_5742.const_mul 3).fun_mul (hf 1 x))).fun_add (core_arithmetic_le_lem_5916.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.absDef_14]; push_cast; ring

end P
end CoreArithmeticNs1418
