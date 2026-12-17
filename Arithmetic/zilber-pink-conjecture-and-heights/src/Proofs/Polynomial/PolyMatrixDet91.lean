import Proofs.Matrix.MatrixDetSubmoduleEq36
import Proofs.Polynomial.PolyMatrixComplex8
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixDetComplexEq43
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixTraceComplexEq2
import Proofs.Matrix.MatrixLinearMapNormIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364 auxDef_10560 aux_sym_4497 aux_sym_5701 aux_sym_9538)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 of_complex_lem_42 norm_eq_of_complex_lem_15 aux_eq_lem_1009 mem_of_subalgebra_complex_lem_2 aux_eq_lem_5899 complex_analytic_of_eventually_lem_3 aux_sym_9676)
open aux_sym_10665.P (aux_sym_8275 aux_eq_lem_10405 aux_sym_4150)
open U
open scoped N.aux_sym_10325

theorem aux_sym_1524 : N.auxDef_11238 := L.aux_lem_11768
theorem aux_sym_78 : N.aux_sym_8136 := L.aux_lem_6194
theorem aux_sym_6407 : N.auxDef_13518 := aux_sym_6671.N.MatrixDetNs35.aux_sym_1032 aux_sym_78 aux_sym_1524
theorem aux_decl_458 : auxDef_10560 := aux_sym_10665.P.aux_lem_13551 aux_sym_78 aux_sym_1524 L.aux_lem_25823 L.aux_lem_31058 L.aux_lem_14089 L.aux_lem_29705

theorem norm_eval_le_of_poly_lem_4 (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem det_aux {n : ℕ} (A B E : aux_sym_5046 n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_3583 D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : aux_sym_5527 D.n}
theorem aux_lt_lem_1105 (h : x ∈ D.X) : 0 < aux_decl_156 D x := aux_sym_10665.P.aux_lt_lem_909 aux_sym_78 aux_sym_1524 h
theorem aux_sym_5029 (h : x ∈ D.X) : aux_decl_156 D x ≤ 1 := let ⟨_, _, c, _⟩ := (aux_decl_458 D).2.2.2.2; (c x h).2.1
theorem aux_ne_zero_lem_479 (hx : x ∈ D.X) (hy : y ∈ D.X) : D.aux_sym_9256 (aux_sym_6806 D x) y ≠ 0 := fun c => (mul_pos (aux_lt_lem_1105 hx) (aux_lt_lem_1105 hy)).ne' (by
  rw [← aux_sym_10665.P.aux_decl_255 aux_sym_78 aux_sym_1524 hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem aux_lem_7335 {M : ℕ} (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ := (((L.aux_lem_8125 D M).1 γ).1 h).1
theorem aux_le_lem_9931 : 0 ≤ aux_sym_2804 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem aux_sym_9005 : aux_sym_2804 D k f y ^ 2 = ‖f y‖ ^ 2 * aux_decl_156 D y ^ k := by
  rw [aux_sym_2804, mul_pow, Real.sq_sqrt (x := aux_decl_156 D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem aux_sym_9458 (h : y ∈ D.X) : aux_sym_2804 D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (aux_lt_lem_1105 h).le (aux_sym_5029 h)))
theorem aux_eq_lem_3502 (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (aux_sym_47 γ y)‖ = ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ ^ k * ‖f y‖) :
    aux_sym_2804 D k f (aux_sym_47 γ y) = aux_sym_2804 D k f y := (sq_eq_sq₀ aux_le_lem_9931 aux_le_lem_9931).1 (by
  rw [aux_sym_9005, aux_sym_9005, e, ← (aux_sym_8275 aux_decl_458 h hy).2.2]; ring)
theorem aux_decl_370 {n : ℕ} (A B : aux_sym_5046 n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem aux_lem_24750 {g : aux_sym_5046 D.n ℝ} (h : AuxNs120 D g) : AuxNs120 D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = aux_sym_135 u + I • aux_sym_135 v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [aux_sym_135, mul_comm I]⟩
  simp only [L.aux_sym_5935, L.aux_sym_8511, mulVec_add, mulVec_smul, ← L.eq_of_matrix_lem_759, L.complex_eq_lem_106, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← aux_decl_370, h.2]⟩
theorem aux_eq_lem_2568 {n : ℕ} (v : aux_sym_3583 n ℤ) : aux_sym_3459 v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def aux_sym_3392 (Z : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem aux_eq_lem_14429 (Z : aux_sym_3583 D.n ℝ) : D.e2 (aux_sym_135 Z) = (aux_sym_3392 Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [aux_sym_3392, map_add, map_add, map_one, AuxStruct54.e2, show ad D.L ℂ (aux_sym_135 Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.complex_eq_lem_106 Z, ← map_pow]
  congr 1
  ext
  simp
theorem aux_eq_lem_4001 (Z v : aux_sym_3583 D.n ℝ) : aux_sym_3392 Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [aux_sym_3392, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.AuxNs3719) (c : aux_sym_3583 a.m ℝ)
def aux_sym_3093 : aux_sym_3583 D.n ℝ := ∑ j, c j • aux_sym_3459 (a.N j)
def G (ζ : ℂ) : aux_sym_5046 D.n ℂ := D.e2 (a.aux_sym_4347 (ζ • aux_sym_135 c))
def aux_sym_5771 (x : aux_sym_3583 D.n ℝ) (ζ : ℂ) : ℂ := D.aux_sym_9256 (aux_sym_6806 D x * G a c ζ) x
def aux_sym_1963 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (x : aux_sym_3583 D.n ℝ) (ζ : ℂ) : ℂ := f (aux_sym_489 x (G a c ζ)) / D.aux_sym_9256 (G a c ζ) x ^ k
theorem eq_of_complex_lem_381 (ζ : ℂ) : a.aux_sym_4347 (ζ • aux_sym_135 c) = ζ • aux_sym_135 (aux_sym_3093 a c) := by
  ext i; simp [AuxStruct54.AuxNs3719.aux_sym_4347, aux_sym_3093, aux_sym_135, aux_eq_lem_2568, Finset.mul_sum, mul_assoc]
theorem aux_eq_lem_2294 (j : Fin a.m) : aux_sym_3093 a (Pi.single j 1) = aux_sym_3459 (a.N j) := by simp [aux_sym_3093, Pi.single_apply]
theorem aux_lem_22086 (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.aux_sym_4347 (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.aux_sym_4347 z)) (funext fun i => by by_cases e : i = j <;> simp [aux_sym_135, e])
theorem aux_lem_22736 (ζ : ℂ) : AuxNs120 D (G a c ζ) := of_complex_lem_42 aux_sym_1524 a _
theorem aux_eq_lem_12250 (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (aux_sym_1524 D).2.1]; rfl
theorem aux_eq_lem_15475 : G a c 0 = 1 := by rw [G, eq_of_complex_lem_381, zero_smul, aux_eq_lem_1009]
theorem aux_sym_6103 (ζ : ℂ) : G a c ζ = 1 + ζ • D.aux_sym_905 (aux_sym_3093 a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.aux_sym_905 (aux_sym_3093 a c) ^ 2 := by
  rw [G, eq_of_complex_lem_381, AuxStruct54.e2, L.aux_sym_8511, smul_pow, smul_comm]; rfl
theorem aux_lem_6033 (p : ℂ) : aux_sym_5904 (subalgebraComplexAnalyticDef_2 p) (G a c) :=
  aux_sym_9621.e2 (D := D) (aux_sym_9621.aux_decl_322 (c := fun ζ : ℂ => ζ • aux_sym_135 c) (complex_analytic_iff_lem_4.2 (analyticAt_id.smul analyticAt_const)) _)
theorem aux_eq_lem_13018 (s : ℝ) : G a c s = (aux_sym_3392 (s • aux_sym_3093 a c)).map ofReal := by
  rw [G, eq_of_complex_lem_381, ← aux_eq_lem_14429]; congr 1; ext; simp [aux_sym_135]
theorem aux_lem_13516 (j : Fin a.m) : ∃ γ ∈ D.aux_sym_5807 3, ∀ i : ℕ, aux_sym_364 D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, aux_sym_8244⟩ := aux_sym_9676 aux_sym_1524 a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, aux_eq_lem_15475]; exact L.aux_eq_lem_9070
  | succ i ih =>
    rw [pow_succ, aux_sym_10665.P.aux_sym_1428, ih, Nat.cast_succ, mul_add, ofReal_add, aux_eq_lem_12250, aux_lem_22086 a j (6 * 1 : ℝ), aux_sym_8244]
    refine congrArg (fun z => _ * D.e2 (a.aux_sym_4347 z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem complex_analytic_lem_42 (g : aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.aux_sym_9256 (g * G a c q) x) p :=
  mem_of_subalgebra_complex_lem_2 ((aux_sym_5904.const g).mul (aux_lem_6033 a c p)) x
theorem poly_complex_le_lem_4 (x : aux_sym_3583 D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = aux_sym_5771 a c x ζ := by
  refine (det_aux (D.aux_sym_68 D.y₀ * aux_sym_6806 D x * D.e2 (D.co D.y₀ x) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀))
    (D.aux_sym_68 D.y₀ * aux_sym_6806 D x * D.aux_sym_905 (aux_sym_3093 a c) * D.e2 (D.co D.y₀ x) * D.aux_sym_68 D.y₀)
    (D.aux_sym_68 D.y₀ * aux_sym_6806 D x * ((2 : ℂ)⁻¹ • D.aux_sym_905 (aux_sym_3093 a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.aux_sym_68 D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, aux_sym_5771, AuxStruct54.aux_sym_9256, aux_sym_6103]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem norm_eq_lem_141 : ‖aux_sym_5771 a c x 0‖ = aux_decl_156 D x := by rw [aux_sym_5771, aux_eq_lem_15475, mul_one, aux_sym_10665.aux_decl_156]
variable (hx : x ∈ D.X)
include hx
theorem aux_lem_1224 (s : ℝ) : complexDef_122 D (G a c s) x (aux_sym_3392 (s • aux_sym_3093 a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • aux_sym_135 c) (fun j => by simp [aux_sym_135]) x hx
  have t' : complexDef_122 D (G a c s) x y := t
  have e := aux_eq_lem_5899 (aux_eq_lem_13018 a c s ▸ t')
  rwa [← e]
theorem aux_sym_6096 (j : Fin a.m) : ⁅aux_sym_3459 (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ aux_sym_3459 (a.N j) = 0 := by rw [L.aux_eq_lem_10312, neg_eq_zero]; exact h
  have h4 := (aux_sym_10665.P.aux_sym_283 hx).2.dotProduct_mulVec_pos (x := aux_sym_3459 (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((aux_eq_lem_2568 _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.trace_eq_lem_82, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, aux_eq_lem_2568, aux_sym_10665.Y.aux_eq_lem_15097, ← map_mul, ← map_mul, (a.aux_sym_1126 j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem aux_eq_lem_14725 : aux_sym_1963 a c k f x 0 = f x := by
  rw [aux_sym_1963, aux_eq_lem_15475, aux_lem_30529 aux_sym_1524 hx N.MatrixDetNs5.aux_lem_2885 (N.MatrixDetNs5.aux_lem_778 hx), aux_sym_10665.P.aux_eq_lem_13875 aux_decl_458 hx, one_pow, div_one]
variable {a c}
theorem aux_sym_456 (h : ∃ y, complexDef_122 D (G a c (I * ζ.im)) x y) : ∃ y, complexDef_122 D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (aux_lem_12298 aux_sym_1524 hx (aux_lem_22736 a c _) t (aux_lem_22736 a c ζ.re)).1 (aux_lem_1224 a c t.1 _)
  rwa [← aux_eq_lem_12250, mul_comm I, re_add_im] at this⟩
section
variable (t : complexDef_122 D (G a c ζ) x y)
include t
theorem aux_sym_10146 : aux_decl_156 D y * ‖D.aux_sym_9256 (G a c ζ) x‖ ^ 2 = ‖aux_sym_5771 a c x (I * (2 * ζ.im : ℝ))‖ := (norm_eq_of_complex_lem_15 aux_sym_1524 a aux_decl_458 (z := ζ • aux_sym_135 c) hx t).trans (by
  rw [aux_sym_5771, G, show -star (ζ • aux_sym_135 c) + ζ • aux_sym_135 c = (I * (2 * ζ.im : ℝ)) • aux_sym_135 c by
    ext j; apply Complex.ext <;> simp [aux_sym_135, two_mul, add_mul]])
theorem aux_ne_zero_lem_550 : D.aux_sym_9256 (G a c ζ) x ≠ 0 := ((aux_decl_458 D).1 _ (aux_lem_22736 a c ζ) x hx y t).1
theorem aux_lem_32942 (g : aux_sym_5046 D.n ℂ) : D.aux_sym_9256 (g * G a c ζ) x = D.aux_sym_9256 g y * D.aux_sym_9256 (G a c ζ) x := ((aux_decl_458 D).1 _ (aux_lem_22736 a c ζ) x hx y t).2.1 g
theorem aux_ne_zero_lem_104 : aux_sym_5771 a c x ζ ≠ 0 := (aux_lem_32942 hx t _).trans_ne (mul_ne_zero (aux_ne_zero_lem_479 hx t.1) (aux_ne_zero_lem_550 hx t))
theorem complex_analytic_lem_40 (h : D.aux_sym_8435 f) : AnalyticAt ℂ (fun q => f (aux_sym_489 x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := aux_sym_8472 aux_sym_1524 aux_sym_6407 hx (aux_lem_6033 a c ζ) (aux_lem_22736 a c) t; complex_analytic_of_eventually_lem_3 h (e.mono fun _ h => h.1) b
theorem complex_analytic_lem_136 (h : D.aux_sym_8435 f) : AnalyticAt ℂ (aux_sym_1963 a c k f x) ζ := (complex_analytic_lem_40 hx t h).div
  (AnalyticAt.pow (f := fun q => D.aux_sym_9256 (G a c q) x) (mem_of_subalgebra_complex_lem_2 (aux_lem_6033 a c ζ) x) k) (pow_ne_zero _ (aux_ne_zero_lem_550 hx t))
theorem norm_eq_lem_86 : ‖aux_sym_1963 a c k f x ζ‖ ^ 2 * ‖aux_sym_5771 a c x (I * (2 * ζ.im : ℝ))‖ ^ k = aux_sym_2804 D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (aux_ne_zero_lem_550 hx t)
  rw [← aux_sym_10146 hx t, aux_sym_1963, aux_lem_30529 aux_sym_1524 hx (aux_lem_22736 a c ζ) t, aux_sym_9005, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem eq_of_complex_lem_89 (h : auxDef_4889 D.L D.y₀ γ) {p : ℂ} (e : aux_sym_364 D γ = G a c p) (l : f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y) :
    aux_sym_1963 a c k f x (ζ + p) = aux_sym_1963 a c k f x ζ := by
  have := (aux_lem_12298 aux_sym_1524 hx (aux_lem_22736 a c ζ) t (aux_eq_lem_10405 h).1).1 ((aux_eq_lem_10405 h).2.2 y t.1)
  rw [aux_sym_1963, aux_sym_1963, add_comm, aux_eq_lem_12250, ← e, aux_lem_30529 aux_sym_1524 hx (N.MatrixDetNs5.aux_sym_2164 (aux_eq_lem_10405 h).1 (aux_lem_22736 a c ζ)) this, aux_lem_30529 aux_sym_1524 hx (aux_lem_22736 a c ζ) t,
    aux_lem_32942 hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (aux_sym_8275 aux_decl_458 h t.1).1)]
theorem aux_eq_lem_4576 : aux_sym_7793 D y x * ‖aux_sym_5771 a c x ζ‖ ^ 2 = aux_decl_156 D x * ‖aux_sym_5771 a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (aux_ne_zero_lem_479 hx t.1)
  rw [← aux_sym_10146 hx t, aux_sym_5771, aux_lem_32942 hx t, aux_sym_7793, norm_mul]
  field_simp
end
theorem norm_le_of_complex_lem_155 {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, complexDef_122 D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖aux_sym_5771 a c x u‖ ≤ ‖aux_sym_5771 a c x v‖ := by
  obtain ⟨p, d, e⟩ := poly_complex_le_lem_4 a c x
  rw [← e, ← e]
  exact norm_eval_le_of_poly_lem_4 p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => aux_ne_zero_lem_104 hx t ((e r).symm.trans z)
theorem aux_le_lem_3152 (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, complexDef_122 D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖aux_sym_5771 a c x (I * s)‖ ≤ ‖aux_sym_5771 a c x (I * t)‖ := by
  have := norm_le_of_complex_lem_155 hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem aux_lem_7330 (j : Fin a.m) : Tendsto (fun t : ℝ => ‖aux_sym_5771 a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := poly_complex_le_lem_4 a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => aux_sym_6096 a hx j (by
    have fix : ∀ s : ℝ, x = aux_sym_3392 (s • aux_sym_3459 (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := aux_lem_1224 a (Pi.single j 1) hx s
      have e := aux_eq_lem_4576 hx t
      have e2 : ∀ ζ, ‖aux_sym_5771 a (Pi.single j 1) x ζ‖ = aux_decl_156 D x := fun ζ => by
        rw [← norm_eq_lem_141 a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [aux_eq_lem_2294] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (aux_lt_lem_1105 hx) 2).ne', aux_sym_7793, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (aux_ne_zero_lem_479 hx t.1))), mul_comm] at e
      exact ((aux_decl_458 D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [aux_eq_lem_4001, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end aux_sym_6671.aux_sym_10278.H
