import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186
import Proofs.CoreArithmetic.PSumEqDeriv
import Proofs.MatrixLinear.PContEq186
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open ComplexAnalyticNs6.WittSubspaceNs1056 (polynomial_rings_lt_lem_158 artinGaloisDef_232 convexMeasureDef_696 shift core_arithmetic_eq_lem_19226 core_arithmetic_eq_lem_9828 core_arithmetic_eq_lem_17600 core_arithmetic_mem_lem_1270 matrix_eq_lem_818 core_arithmetic_mem_lem_1142)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n n' : ℕ} (c : MatrixLinearNs44 μ n) {y : IsPolynomialRingsEqPred490 D.n ℝ} {x : IsPolynomialRingsEqPred490 D.n ℂ}

theorem matrix_linear_eq_zero_lem_1568 (h : y ∈ D.X) {u z : IsPolynomialRingsEqPred490 D.n ℂ} (a : D.artinGaloisDef_152 y *ᵥ u = -I • u) (b : D.artinGaloisDef_152 y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h)) (shift a) b
theorem matrix_linear_eq_lem_13384 (p : Fin K.N) : D.artinGaloisDef_152 D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_zero_lem_130 K.toComplexAnalyticNs30 (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem polynomial_rings_mem_lem_2 (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem sum_eq_lem_792 (c' : MatrixLinearNs44 μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, polynomial_rings_mem_lem_2 c]
  simp only [← c'.sp]
theorem sum_eq_lem_1086 (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.matrix_linear_le_of_matrix_lem_2 (K.Bᵀ p) (K.Bᵀ q) a
    rw [matrix_linear_eq_zero_lem_1568 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_13384 p) (matrix_linear_eq_lem_13384 q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, polynomial_rings_mem_lem_2 c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem mvpoly_poly_deriv_eq_lem_24 : FinrankSubmoduleStruct2 := fun D K μ n c => ⟨sum_eq_lem_1086 c, fun n' c' B h k => by
  have matrix_linear_le_lem_2338 : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have mvpolyPolyDef_976 : ∀ i (b : μ.M) (r : IsPolynomialRingsEqPred490 D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (mvpolyPolyDef_976 i b r)).mpr (add_mem (matrix_linear_le_lem_2338 b.2 a) (matrix_linear_le_lem_2338 ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [MatrixLinearNs44.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => matrix_linear_le_lem_2338 ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        matrix_linear_le_lem_2338 ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, sum_eq_lem_792 c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def PolynomialRingsNs1928 (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem PolynomialRingsNs1928.add (h : PolynomialRingsNs1928 μ y a z) (h' : PolynomialRingsNs1928 μ y a' z') : PolynomialRingsNs1928 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem PolynomialRingsNs1928.mul (h : PolynomialRingsNs1928 μ y a z) (h' : PolynomialRingsNs1928 μ y a' z') : PolynomialRingsNs1928 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem PolynomialRingsNs1928.const (z : ℂ) : PolynomialRingsNs1928 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 : PolynomialRingsNs1928 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ PolynomialRingsNs1928.const hy 0
theorem PolynomialRingsNs1928.mvpoly_poly_eq_lem : PolynomialRingsNs1928 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ PolynomialRingsNs1928.const hy 1
theorem PolynomialRingsNs1928.smul (s : ℂ) (h : PolynomialRingsNs1928 μ y a z) : PolynomialRingsNs1928 μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (PolynomialRingsNs1928.const hy s).mul hy h
theorem PolynomialRingsNs1928.mvpoly_poly_eq_lem_14 (h : PolynomialRingsNs1928 μ y a z) : PolynomialRingsNs1928 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem PolynomialRingsNs1928.core_arithmetic_prop_lem_8 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, PolynomialRingsNs1928 μ y (a i) (z i)) (s : Finset ι) :
    PolynomialRingsNs1928 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem PolynomialRingsNs1928.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, PolynomialRingsNs1928 μ y (a i) (z i)) (s : Finset ι) :
    PolynomialRingsNs1928 μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact PolynomialRingsNs1928.mvpoly_poly_eq_lem hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem PolynomialRingsNs1928.sum_eq_zero_lem_46 {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ PolynomialRingsNs1928 μ y (b i) 0) : PolynomialRingsNs1928 μ y (∑ i, a i * b i) 0 := by
  simpa using PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun i => PolynomialRingsNs1928.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem matrix_linear_mem_lem_930 (h : a ∈ μ.O y) (x : IsPolynomialRingsEqPred490 D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem matrix_eq_lem_1306 (x : IsPolynomialRingsEqPred490 D.n ℂ) (p : Fin K.N) : PolynomialRingsNs1928 μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, PolynomialRingsNs1928 μ y (S i j) (S' i j)) →
      (∀ j, PolynomialRingsNs1928 μ y (u j) (u' j)) → ∀ i, PolynomialRingsNs1928 μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, PolynomialRingsNs1928 μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact PolynomialRingsNs1928.core_arithmetic_prop_lem_8 hy (fun k => (mv (fun i j => PolynomialRingsNs1928.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (PolynomialRingsNs1928 μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (PolynomialRingsNs1928.const hy _))) univ
  have artinGaloisDef_132 := fun j => PolynomialRingsNs1928.const (μ := μ) hy (x j)
  rw [congrFun (μ.convexMeasureDef_152 x) p, PolynomialRingsNs280.e2, matrix_linear_eq_lem_11984, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => PolynomialRingsNs1928.const hy (K.A i j)) (fun j => ((artinGaloisDef_132 j).add hy ((mv Z artinGaloisDef_132 j).mvpoly_poly_eq_lem_14 hy)).add hy
    (PolynomialRingsNs1928.mul hy (by simpa only [map_inv₀, map_ofNat] using PolynomialRingsNs1928.const (μ := μ) hy 2⁻¹) (mv Z (mv Z artinGaloisDef_132) j))) p
end

theorem coeff_sum_eq_lem_40 (w : List (Fin n)) (b : Fin n) (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (sum_eq_of_has_deriv_lem _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [MatrixLinearNs44.row, mul_comm]
variable {c}
theorem abs_mem_lem_296 (r : c.MatrixLinearNs2330 y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem coeff_le_lem_120 (r : c.MatrixLinearNs2330 y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  abs_mem_lem_296 r w (matrix_linear_mem_lem_930 r.1 (r.2 b).1 _)
theorem matrix_linear_prop_lem_1022 (r : c.MatrixLinearNs2330 y) (w : List (Fin n)) (b : Fin n) (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    PolynomialRingsNs1928 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  coeff_sum_eq_lem_40 c w b x ▸ PolynomialRingsNs1928.core_arithmetic_prop_lem_8 r.1 (fun k => PolynomialRingsNs1928.mul r.1 ⟨coeff_le_lem_120 r w b k, rfl⟩ (PolynomialRingsNs1928.const r.1 (x k))) univ
theorem matrix_linear_iff_lem_694 (r : c.MatrixLinearNs2330 y) {k : ℕ} : c.ArtinGaloisNs2974 y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    PolynomialRingsNs1928 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ matrix_linear_prop_lem_1022 r w b x, fun e => (matrix_linear_prop_lem_1022 r w b x).2.symm.trans e.2⟩

variable (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)
include ch artinGaloisDef_260
theorem matrix_linear_iff_lem_66 (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2 y hy).1
  rw [← inv_eq_left_inv (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem (p ▸ core_arithmetic_eq_lem_19226 D.mem _))]
  have k : ∀ u z, ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D (CombinatoricsGraphNs1064.P.E D y *ᵥ u) z = ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D u ((CombinatoricsGraphNs1064.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_162, MatrixLinearNs2814.matrix_linear_mem_lem_2370 (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, ← mul_nonsing_inv_cancel_left _ (D.mvpoly_poly_coeff_ne_zero_lem y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, h, map_zero]
  · rw [ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, h, map_zero]
theorem matrix_det_eq_lem_252 (hy : y ∈ D.X) : (∀ a ∈ μ.O y, PolynomialRingsNs1928 μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← matrix_linear_iff_lem_66 ch artinGaloisDef_260 hy, ← K.matrixLinearDef_184.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (matrix_eq_lem_1306 hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun p => ⟨matrix_linear_mem_lem_930 hy m (K.Bᵀ p), (congrArg (PolynomialRingsNs1928 μ y _) (congrFun this p)).mp (matrix_eq_lem_1306 hy x p)⟩
theorem matrix_linear_eq_lem_1558 (sp : IsLinIndepExistsPred20) (hy : y ∈ D.X) (h : ∀ z, D.artinGaloisDef_152 y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : MatrixLinearNs650 D x :=
  sp D x (.inl fun y' m => (matrix_linear_iff_lem_66 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) ch artinGaloisDef_260 ((CombinatoricsGraphNs1064.P.norm_mem_lem hy).ge m)).1 (h _ (by
    change D.artinGaloisDef_152 y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 hy) _))))

theorem mvpoly_poly_ideal_eq_zero_lem_10 (sp : IsLinIndepExistsPred20) : IsMvpolyPolyAbsExistsPred4 := fun D K μ n c => by
  have core_arithmetic_ne_zero_lem_632 : ∀ x y, D.artinGaloisDef_152 y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [matrix_eq_lem_818, h]
  have z : ∀ x, MatrixLinearNs650 D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2.2.2 _ (matrix_eq_lem_1306 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 (core_arithmetic_ne_zero_lem_632 x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (coeff_sum_eq_lem_40 c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => matrix_linear_mem_lem_930 hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, PolynomialRingsNs1928 μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun b => ⟨d b a m, h b⟩
  have matrix_linear_le_of_matrix_lem_2 : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.matrix_linear_le_of_matrix_lem_2 z x (c.t b)
  have s0 : ∀ x, c.ArtinGaloisNs2974 y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (matrix_linear_iff_lem_694 r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [matrix_linear_le_of_matrix_lem_2, neg_zero, add_zero, List.foldr] using (PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i => ⟨t z i, h [i] b le_rfl⟩).mvpoly_poly_eq_lem_14 hy)⟩
  have linear_recurrence_eq_lem_486 : ∀ x, (∀ b, PolynomialRingsNs1928 μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, PolynomialRingsNs1928 μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.ArtinGaloisNs2974 y 1 x := fun x h =>
    (matrix_linear_iff_lem_694 r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      PolynomialRingsNs1928 μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 h _ (t (K.Bᵀ p) b)).add hy (((matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).mvpoly_poly_eq_lem_14 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (PolynomialRingsNs1928 μ y · 0) (by linear_combination μ.matrix_linear_le_of_matrix_lem_2 (K.Bᵀ p) x (c.t b))).mpr this
  have IsCoreArithmeticLtPred24 := convexMeasureDef_696 (core_arithmetic_mem_lem_1270 hy)
  have mp : ∀ x, D.pm y *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = 0 := fun x => by
    rw [matrix_eq_lem_818, core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy), sub_eq_zero.2 (by rw [mulVec_smul, core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy)]), smul_zero]
  have h_step_hyp_43708 : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D _ _ = 0
      rw [ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, matrix_eq_lem_1910, map_neg, ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_522, mulVec_mulVec, CombinatoricsGraphNs1064.P.matrixLinearDef_184 hy (core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (matrix_linear_iff_lem_694 r).1 h [] b le_rfl, fun h => (matrix_linear_iff_lem_694 r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 h _ (r.2 b).1⟩, ⟨fun h => matrix_linear_eq_lem_1558 ch artinGaloisDef_260 sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => matrix_linear_eq_lem_1558 ch artinGaloisDef_260 sp hy fun u _ => ?_, fun h => (matrix_linear_iff_lem_694 r).2 fun w b _ =>
        (z x h w _).symm ▸ PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.artinGaloisDef_152 y *ᵥ (x - D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x) = 0 := by
      rw [matrix_eq_lem_818, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy), core_arithmetic_mem_lem_1142, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x) = 0 := by
      rw [← core_arithmetic_eq_lem_17600 ((shift e _).trans (by rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, h_step_hyp_43708, sub_zero]
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, core_arithmetic_ne_zero_lem_632 _ _ a0]
  · rw [← sub_add_cancel x (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x), dotProduct_add, ← (matrix_linear_prop_lem_1022 r w b _).2, z _ h, (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2, zero_add]
    exact linear_recurrence_eq_lem_486 _ (fun b => ⟨(matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, h_step_hyp_43708]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (matrix_linear_iff_lem_694 r).1 h
    have h2 := (s0 _ (linear_recurrence_eq_lem_486 (ad D.L ℂ u *ᵥ x) fun b => ⟨(matrix_det_eq_lem_252 ch artinGaloisDef_260 hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [matrix_linear_le_of_matrix_lem_2, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).mvpoly_poly_eq_lem_14 hy)⟩)).2 u
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (mvpoly_poly_eq_lem_10 y) (-I) (core_arithmetic_ne_zero_lem_632 _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y)) k))) (fun z => by
      rw [matrix_eq_lem_1910, matrix_eq_lem_818]
      simp only [PolynomialRingsNs280.artinGaloisDef_152, mulVec_add, mulVec_neg, mulVec_smul, IsCoreArithmeticLtPred24]
      match_scalars <;> ring_nf <;> simp) i b).add hy (PolynomialRingsNs1928.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [PolynomialRingsNs1928.mvpoly_poly_eq_lem hy, PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy]))
    rw [neg_add_cancel_right] at this
    exact (matrix_linear_prop_lem_1022 r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end PureShimura.MatrixLinearNs2048.P
