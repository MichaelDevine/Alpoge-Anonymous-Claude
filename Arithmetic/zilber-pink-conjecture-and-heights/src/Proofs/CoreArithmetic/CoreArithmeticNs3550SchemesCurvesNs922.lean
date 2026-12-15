import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.MatrixLinear.CoreArithmeticNs3550PolynomialRingsNs922
import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearExists
import Proofs.MatrixLinear.PMatrixLinearEqPart5
import Proofs.PolynomialRings.PAbsEqZero
import Proofs.CoreArithmetic.ConvexMeasureNs1604CoreArithmeticEq
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.CoreArithmeticNs3550
open Matrix Finset Filter Topology PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ψ : T.F →+* μ.M} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "AlgClosureLoc2" => algebraMap ℂ (MatrixLinearNs186.M μ)

variable (μ) in
def SchemesCurvesNs922 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, PolynomialRingsNs1928 μ y a (f y)
variable (μ) in
theorem SchemesCurvesNs922.ex (h : f ∈ D.IsNormAbsExistsPred8) : ∃ a, SchemesCurvesNs922 μ f a :=
  (μ.mvpoly_poly_ne_zero_lem_320 f h 1 (CoreArithmeticNs3660 D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem SchemesCurvesNs922.eq (h : SchemesCurvesNs922 μ f a) (h' : SchemesCurvesNs922 μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  matrix_linear_eq_lem_12000 fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem SchemesCurvesNs922.mul (h : SchemesCurvesNs922 μ f a) (h' : SchemesCurvesNs922 μ f' a') : SchemesCurvesNs922 μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem SchemesCurvesNs922.pow (h : SchemesCurvesNs922 μ f a) (n : ℕ) : SchemesCurvesNs922 μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => PolynomialRingsNs1928.mvpoly_poly_eq_lem hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem SchemesCurvesNs922.const (z : ℂ) : SchemesCurvesNs922 μ (fun _ => z) (AlgClosureLoc2 z) := fun _ hy => PolynomialRingsNs1928.const hy z
theorem SchemesCurvesNs922.deriv_sum_eq_of_coeff_lem (h : SchemesCurvesNs922 μ f a) (p : Fin K.N) :
    SchemesCurvesNs922 μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨matrix_linear_mem_lem_930 hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def ArtinGaloisNs2734 (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem SchemesCurvesNs922.deriv_dvd_lem {Θ : Fin (K.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, SchemesCurvesNs922 μ (Θ i) (Z i)) :
    SchemesCurvesNs922 μ (MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 Θ) (ArtinGaloisNs2734 Z) := fun y hy => by
  unfold ArtinGaloisNs2734 MatrixLinearNs806.deriv_dvd_lem
  refine MatrixLinearNs1360.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).deriv_sum_eq_of_coeff_lem p y hy]
theorem SchemesCurvesNs922.matrix_linear_le_lem_816 (h : SchemesCurvesNs922 μ (matrixLinearDef_550 o F) a) (h' : SchemesCurvesNs922 μ (matrixLinearDef_550 o G) a') : SchemesCurvesNs922 μ (matrixLinearDef_550 o (F * G)) (a * a') := fun y hy => by
  rw [matrix_linear_eq_lem_898]; exact h.mul h' y hy
theorem SchemesCurvesNs922.matrix_linear_ne_zero_lem_268 (h : SchemesCurvesNs922 μ (matrixLinearDef_550 o F) a) (n : ℕ) : SchemesCurvesNs922 μ (matrixLinearDef_550 o (F ^ n)) (a ^ n) := fun y hy => by
  rw [matrixLinearDef_550, map_pow]; exact h.pow n y hy
theorem tot_deg_le_of_mvpoly_poly_lem_204 (h : T.PolynomialRingsNs64 j F) (n : ℕ) : T.PolynomialRingsNs64 (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def CoreArithmeticNs2062 : Subring μ.M where
  carrier := {a | ∃ f ∈ D.IsNormAbsExistsPred8, SchemesCurvesNs922 μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (CoreArithmeticNs3660 D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (CoreArithmeticNs3660 D).one_mem, fun _ hy => PolynomialRingsNs1928.mvpoly_poly_eq_lem hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (CoreArithmeticNs3660 D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (CoreArithmeticNs3660 D).zero_mem, fun _ hy => PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (CoreArithmeticNs3660 D).neg_mem p, fun y hy => (q y hy).mvpoly_poly_eq_lem_14 hy⟩
theorem core_arithmetic_mem_lem_436 (z : ℂ) : AlgClosureLoc2 z ∈ CoreArithmeticNs2062 μ := ⟨_, (CoreArithmeticNs3660 D).algebraMap_mem z, SchemesCurvesNs922.const z⟩
theorem core_arithmetic_mem_lem_96 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (p : Fin K.N) (a : μ.M) (h : a ∈ CoreArithmeticNs2062 μ) : μ.ξ (K.Bᵀ p) a ∈ CoreArithmeticNs2062 μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := finrankDef_12 D K.toComplexAnalyticNs30
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_mem_lem_1202 hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.deriv_sum_eq_of_coeff_lem p⟩
theorem core_arithmetic_mem_lem_944 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (x : IsPolynomialRingsEqPred490 D.n ℂ) (a : μ.M) (h : a ∈ CoreArithmeticNs2062 μ) : μ.ξ x a ∈ CoreArithmeticNs2062 μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := finrankDef_12 D K.toComplexAnalyticNs30
  have v : ∀ p, μ.v p ∈ CoreArithmeticNs2062 μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map AlgClosureLoc2 *ᵥ μ.v) i j ∈ CoreArithmeticNs2062 μ :=
    matrix_linear_mem_lem_1954 D.L.c (core_arithmetic_mem_lem_602 (A := K.B.map AlgClosureLoc2) (fun k p => core_arithmetic_mem_lem_436 (K.B k p)) v)
  have two := core_arithmetic_mem_lem_436 (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (core_arithmetic_mem_lem_96 finrankDef_12 p a h)
  rw [congrFun (μ.convexMeasureDef_152 x) p]
  exact core_arithmetic_mem_lem_602 (A := K.A.map AlgClosureLoc2) (fun p i => core_arithmetic_mem_lem_436 (K.A p i)) (core_arithmetic_mem_lem_602 (x := AlgClosureLoc2 ∘ x) (matrix_mem_lem_118 Z two) fun k => core_arithmetic_mem_lem_436 (x k)) p
theorem det_mem_lem_20 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ CoreArithmeticNs2062 μ) : ArtinGaloisNs2734 Z ∈ CoreArithmeticNs2062 μ := by
  unfold ArtinGaloisNs2734
  refine (PolynomialRingsNs922.det (e := 0) fun i j => .convexMeasureDef_16 ?_).core_arithmetic_eq_zero_lem_8
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, core_arithmetic_mem_lem_96 finrankDef_12 p _ (h i)]
theorem matrix_mem_lem_108 (c : MatrixLinearNs2048.MatrixLinearNs44 μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem core_arithmetic_eq_lem_13602 (g : T.G) (hF : T.PolynomialRingsNs64 j F) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    matrixLinearDef_550 o (T.ρ g⁻¹ F) y * D.detDef_26 (coeff_deg_sum_mem_lem (o.mat g)) y ^ (T.k * j) = matrixLinearDef_550 o F (submoduleMatrixMatrixDef_2 (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.matrix_linear_eq_lem_3452 g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, matrixLinearDef_550, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ)
include abs_exists_lem_148
theorem mvpoly_poly_exists_lem_126 {u : T.F} (hF : T.PolynomialRingsNs64 j F) (hG : T.PolynomialRingsNs64 j G) (e : T.φ u * T.ι G = T.ι F) (h : SchemesCurvesNs922 μ (matrixLinearDef_550 o F) a)
    (h' : SchemesCurvesNs922 μ (matrixLinearDef_550 o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := inj_eq_lem_352 (by rw [← e, z, map_zero, mul_zero])
    have k : SchemesCurvesNs922 μ (fun _ => 0) 0 := fun _ hy => PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy
    rw [h.eq k fun y _ => by rw [z', matrixLinearDef_550, map_zero], h'.eq k fun y _ => by rw [z, matrixLinearDef_550, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := matrix_linear_exists_lem_940 (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.polynomial_rings_exists_lem ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine polynomial_rings_ne_zero_lem_304 hy (((matrix_linear_eventually_lem_178 μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (abs_exists_lem_148.val (o.sec x) u (matrixLinearDef_550 o F x / matrixLinearDef_550 o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := PolynomialRingsNs1928.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (MatrixLinearNs476 : μ.M),
    (∀ i, T.PolynomialRingsNs64 1 (z i)) → z 0 ≠ 0 → T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.convex_measure_eq_lem_7024 t → (∀ i, SchemesCurvesNs922 μ (matrixLinearDef_550 o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    SchemesCurvesNs922 μ (matrixLinearDef_550 o J) MatrixLinearNs476 → MatrixLinearNs476 = l * ArtinGaloisNs2734 Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((core_arithmetic_eq_lem_16654 T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((core_arithmetic_eq_lem_16654 T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := abs_exists_lem_148.co _ a₀
  obtain ⟨ν, hν⟩ := SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (j := 1) T.val_fld_3136.2)
  have polynomial_rings_lt_lem_158 := (isUnit_det_of_left_inverse (matrix_mem_lem_108 c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z MatrixLinearNs476 matrix_linear_mem_lem_1776 z0 artinGaloisDef_1498 ht hj IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (ArtinGaloisNs2390.sumDef ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have IsSchemesCurvesNeZeroPred10 : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (mvpoly_poly_exists_lem_126 abs_exists_lem_148 (matrix_linear_mem_lem_1776 (b.cast h).succ) (matrix_linear_mem_lem_1776 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 z0)]) (IsConvexMeasureExistsPred82 b.succ) (IsConvexMeasureExistsPred82 0)).symm
  have d := tot_deg_le_of_mvpoly_poly_lem_204 (matrix_linear_mem_lem_1776 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have matrix_linear_eq_lem_9940 := mvpoly_poly_exists_lem_126 abs_exists_lem_148 (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) artinGaloisDef_1498 (matrix_linear_eq_lem_8798 d (j' := 1) T.val_fld_3136.2)
    (by rw [hj, CombinatoricsGraphNs618.convex_measure_eq_lem_7024, map_mul T.ι, map_pow T.ι]; ring) matrix_eq_zero_lem_168 ((SchemesCurvesNs922.matrix_linear_ne_zero_lem_268 (F := z 0) (IsConvexMeasureExistsPred82 0) _).matrix_linear_le_lem_816 hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← matrix_linear_eq_lem_9940, ArtinGaloisNs2734, det_card_eq_lem_6 (fun p => μ.ξ (K.Bᵀ p)) Z _ IsSchemesCurvesNeZeroPred10, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ polynomial_rings_lt_lem_158)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit abs_exists_lem_148

theorem core_arithmetic_eq_lem_3614 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (el : MatrixLinearNs826.IsAbsExistsPred82) (polynomial_rings_mem_lem_312 : CoreArithmeticNs830) (ln : IsPolynomialRingsEqPred850) : IsSchemesCurvesExistsPred80 := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := polynomial_rings_mem_lem_312 D K
  obtain ⟨ψ, abs_exists_lem_148⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam abs_exists_lem_148 h
  obtain ⟨c, mvpoly_poly_coeff_le_lem_128, r⟩ := mvpoly_poly_coeff_eq_zero_lem_46 fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, matrixLinearDef_550 o (m.J I) y =
      μ.val c l * MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 (fun i => matrixLinearDef_550 o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m.matrix_linear_mem_lem_1776 (I b.succ), m.matrix_linear_mem_lem_1776 (I 0), rfl⟩
    have e := m.jac I t ht
    have artinGaloisDef_1498 := SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have linear_recurrence_eq_lem_96 : matrixLinearDef_550 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have ideal_zmod_eventually_lem : m.J I = 0 := inj_eq_lem_352 (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have polynomial_rings_lt_lem_158 : MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 (fun i => matrixLinearDef_550 o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun linear_recurrence_eq_lem_96 y) (fun p => ?_) j
          show fderiv ℂ (fun v => matrixLinearDef_550 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [linear_recurrence_eq_lem_96]; simp
      rw [ideal_zmod_eventually_lem, polynomial_rings_lt_lem_158, zero_pow T.kpos.ne', mul_zero, matrixLinearDef_550, map_zero]
    have matrix_linear_nonempty_lem_12 : ∀ g, MatrixLinearNs826.PolynomialRingsNs2040 D g → matrixLinearDef_550 o (m.J I) (submoduleMatrixMatrixDef_2 g *ᵥ c) =
        μ.val c l * MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 (fun i => matrixLinearDef_550 o (m.z (I (i.cast (congrArg (· + 1) h))))) (submoduleMatrixMatrixDef_2 g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (ConvexMeasureNs1604.core_arithmetic_exists_lem_762 hg.1)
      obtain ⟨π, p, -⟩ := (core_arithmetic_eq_lem_16654 T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z IsConvexMeasureExistsPred82 using fun i : Fin (K.N + 1) => SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (can.2.1 1 _ (m.matrix_linear_mem_lem_1776 (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨MatrixLinearNs476, matrix_eq_zero_lem_168⟩ := SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (can.2.1 _ _ artinGaloisDef_1498))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z MatrixLinearNs476 (fun i => can.2.1 1 _ (m.matrix_linear_mem_lem_1776 _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ artinGaloisDef_1498)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (matrix_linear_eq_lem_8470 _ _) (matrix_linear_eq_lem_8470 _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← matrix_linear_eq_lem_8470 _ (m.J I), ← matrix_linear_eq_lem_8470 _ (m.z (I 0)), e, map_mul, map_pow]) IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168
      have v : matrixLinearDef_550 o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (matrix_eq_zero_lem_168 c mvpoly_poly_coeff_le_lem_128).2.symm.trans ((congrArg (μ.val c) q).trans (PolynomialRingsNs1928.mul mvpoly_poly_coeff_le_lem_128 ⟨r (), rfl⟩ ((SchemesCurvesNs922.deriv_dvd_lem IsConvexMeasureExistsPred82).pow T.k c mvpoly_poly_coeff_le_lem_128)).2)
      have w := (ArtinGaloisNs2080.P.det_eq_lem_24 K.toComplexAnalyticNs30 (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (ArtinGaloisNs2080.P.matrixLinearDef_888 cn hg.1 hx))
        (core_arithmetic_eq_lem_13602 (o := o) g (m.matrix_linear_mem_lem_1776 (I (i.cast (congrArg (· + 1) h)))) hx)) mvpoly_poly_coeff_le_lem_128).trans
        (ArtinGaloisNs2080.P.polynomial_rings_eq_lem_1120 K.toComplexAnalyticNs30 hc ce cn (k := T.k * 1) hg.1 mvpoly_poly_coeff_le_lem_128 fun i => (matrix_linear_mem_lem_2644 o (m.matrix_linear_mem_lem_1776 (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (ArtinGaloisNs2080.P.matrixLinearDef_888 cn hg.1 mvpoly_poly_coeff_le_lem_128))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← core_arithmetic_eq_lem_13602 g artinGaloisDef_1498 mvpoly_poly_coeff_le_lem_128, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, mvpolyPolyMvpolyDef_202⟩ := (hc D.n D.L c (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_1270 mvpoly_poly_coeff_le_lem_128)).2.2.2.2.2.1 y ((ce D c mvpoly_poly_coeff_le_lem_128).1.ge hy)
    have cl := mem_closure_image (f := fun g : CoreArithmeticNs1920 D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c mvpoly_poly_coeff_le_lem_128 Y ((ce D c mvpoly_poly_coeff_le_lem_128).2.1.le hY))
    rw [← mvpolyPolyMvpolyDef_202] at cl
    choose Z IsConvexMeasureExistsPred82 using fun i : Fin (K.N + 1) => SchemesCurvesNs922.ex μ (matrix_linear_mem_lem_2644 o (m.matrix_linear_mem_lem_1776 (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := det_mem_lem_20 finrankDef_12 fun i => ⟨_, matrix_linear_mem_lem_2644 o (m.matrix_linear_mem_lem_1776 _), IsConvexMeasureExistsPred82 i⟩
    have hG := (CoreArithmeticNs3660 D).sub_mem (matrix_linear_mem_lem_2644 o artinGaloisDef_1498) ((CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).algebraMap_mem (μ.val c l)) ((CoreArithmeticNs3660 D).pow_mem
      (ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_mem_lem_1202 abelianHeightsDef_260 fun y hy => (SchemesCurvesNs922.deriv_dvd_lem IsConvexMeasureExistsPred82 y hy).2.symm.trans (complexAnalyticDef_38 y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((CombinatoricsGraphNs1064.P.cont_deriv_eq_lem_2 K.toComplexAnalyticNs30 hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (matrix_linear_nonempty_lem_12 g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c mvpoly_poly_coeff_le_lem_128
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.core_arithmetic_eq_lem_19028 (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c mvpoly_poly_coeff_le_lem_128).trans (by rw [z, zero_mul]), mul_zero])
end PureShimuraBounds.C.CoreArithmeticNs3550
