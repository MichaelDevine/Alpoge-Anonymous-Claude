import Proofs.MatrixLinear.CoreArithmeticNs1276Sum148
import Proofs.CoreArithmetic.GPolynomialRingsNs2228
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402

set_option autoImplicit false

noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
open Polynomial PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.MatrixLinearNs14 PureShimura.CombinatoricsGraphNs1064.P
open CoreArithmeticNs3762 (mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
open G (submoduleMatrixDef mk coreArithmeticDef_1672 matrix_linear_mem_lem_1170 core_arithmetic_eq_lem_20770)

variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) {F F' : T.X → ℂ} {j : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem submodule_mem_lem_284 {f : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.IsNormAbsExistsPred8) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 y))

theorem polynomial_rings_ne_zero_lem_376 (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem matrix_linear_exists_lem_22 (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1

theorem core_arithmetic_eq_lem_16850 (a : MatrixLinearNs2814 j F) (b : MatrixLinearNs2814 j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := matrix_linear_exists_lem_22 o x
  rw [k, a, b, e _ (polynomial_rings_ne_zero_lem_376 o x)]

theorem core_arithmetic_eq_lem_9682 (a : MatrixLinearNs2814 j F) (g : T.G) : MatrixLinearNs2814 j fun x => F (g • x) := fun s x => by
  simp only [T.polynomialRingsDef_124]; exact a s _

theorem core_arithmetic_ne_zero_lem_684 (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem schemes_curves_eq_lem_2 (a : MatrixLinearNs2814 j F) (g : T.G) (h : y ∈ D.X) : D.detDef_26 (coeff_deg_sum_mem_lem (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (mvpoly_poly_eq_lem_4 (o.mat g) y)) = D.detDef_26 (coeff_deg_sum_mem_lem (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem convexMeasureDef_42 {γ : matrixLinearDef_768 D.n} {g : T.G} (e : o.mat g = matrixMatrixDef_106 γ.1) : coeff_deg_sum_mem_lem (o.mat g) = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ ∧ ∀ y, mvpoly_poly_eq_lem_4 (o.mat g) y = arithmeticAction γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ)⟩

def coreArithmeticDef_2818 (x : T.X) : (submoduleMatrixDef D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, polynomial_rings_ne_zero_lem_376 o x⟩) (matrix_linear_exists_lem_22 o x).choose.1
include m

theorem core_arithmetic_eq_lem_19428 (s : ℂˣ) (h : y ∈ D.X) (P : (submoduleMatrixDef D)[X]) : coreArithmeticDef_2818 o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : submoduleMatrixDef D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.core_arithmetic_eq_lem_19028 (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((matrix_linear_exists_lem_22 o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : submoduleMatrixDef D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.matrix_linear_mem_lem_1776 (I 0) _ (o.sec y), pow_one] using k.symm))

theorem core_arithmetic_mem_lem_688 (a : submoduleMatrixDef D) : MatrixLinearNs2814 j (coreArithmeticDef_2818 o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), coreArithmeticDef_2818 o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := matrix_linear_exists_lem_22 o x
    rw [k, smul_smul]
    simp only [core_arithmetic_eq_lem_19428 o m _ (polynomial_rings_ne_zero_lem_376 o x), eval₂_monomial, Units.val_mul]
    ring
  · have := core_arithmetic_eq_lem_19428 o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : MatrixLinearNs2814 j F) (b : (fun y => F (o.sec y)) ∈ D.IsNormAbsExistsPred8) : ∃ P, ∀ x, coreArithmeticDef_2818 o x P = F x :=
  ⟨_, core_arithmetic_eq_lem_16850 o (core_arithmetic_mem_lem_688 o m (mk b)).1 a (core_arithmetic_mem_lem_688 o m (mk b)).2⟩

theorem core_arithmetic_mem_lem_304 (P : (submoduleMatrixDef D)[X]) : (fun y => coreArithmeticDef_2818 o (o.sec y) P) ∈ D.IsNormAbsExistsPred8 :=
  core_arithmetic_mem_lem_1202 (matrix_linear_mem_lem_1170 (P.eval 1)) fun y h => by
    have := core_arithmetic_eq_lem_19428 o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (core_arithmetic_eq_lem_20770 _ h).symm

theorem poly_eq_lem_150 (P Q : (submoduleMatrixDef D)[X]) (e : ∀ x, coreArithmeticDef_2818 o x P = coreArithmeticDef_2818 o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : submoduleMatrixDef D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((core_arithmetic_eq_lem_19428 o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (core_arithmetic_eq_lem_19428 o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem convexMeasureDef_4 (f : T.R) : ∃ P, ∀ x, coreArithmeticDef_2818 o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
  choose P e using fun j => (T.val_lt_lem_294 (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.polynomial_rings_iff_lem_218 M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.PolynomialRingsNs2228) {C : D.LinearRecurrenceNs6} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem polynomial_rings_eq_lem_5700 (g : T.G) (P : (submoduleMatrixDef D)[X]) : ∃ Q, ∀ x, coreArithmeticDef_2818 o x Q = coreArithmeticDef_2818 o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.matrix_linear_le_lem_368 D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (core_arithmetic_eq_lem_9682 (core_arithmetic_mem_lem_688 o m a).1 g⁻¹) (core_arithmetic_mem_lem_1202 (G.core_arithmetic_mem_lem_1058 c c Y.hc Y.ce (core_arithmetic_ne_zero_lem_684 o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := CoreArithmeticNs3660 D) (pow_mem (det_norm_ne_zero_lem Y.cn (coeff_deg_sum_mem_lem (o.mat g))) (T.k * j)) (core_arithmetic_mem_lem_304 o m (monomial j a)))) fun y h => ?_)
    have := (schemes_curves_eq_lem_2 o (core_arithmetic_eq_lem_9682 (core_arithmetic_mem_lem_688 o m (j := j) a).1 g⁻¹) g (y := mvpoly_poly_eq_lem_4 (o.mat g⁻¹) y) ((core_arithmetic_ne_zero_lem_684 o g⁻¹).2 y h)).2
    rw [← G.core_arithmetic_eq_lem_9512, ← map_mul, mul_inv_cancel, map_one, G.matrix_linear_ne_zero_lem_240] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem matrix_sum_iff_lem_6 (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.core_arithmetic_eq_of_matrix_lem_476 g

include p in
theorem coreArithmeticDef_8 (a : MatrixLinearNs2814 j F) (b : (fun y => F (o.sec y)) ∈ D.IsNormAbsExistsPred8) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.polynomial_rings_iff_lem_218 M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (matrixMatrixDef_106 γ.1)).2 (G.MatrixLinearNs2386.core_arithmetic_eq_lem_134 (β := matrixMatrixDef_106 γ⁻¹.1) ⟨(G.core_arithmetic_mem_lem_410 u).2.2, (G.core_arithmetic_mem_lem_410 (inv_mem u)).2.2,
      by rw [← G.matrix_eq_lem_1324, inv_mul_cancel]; exact L.matrix_eq_lem_1670, by rw [← G.matrix_eq_lem_1324, mul_inv_cancel]; exact L.matrix_eq_lem_1670⟩)
    have := (schemes_curves_eq_lem_2 o a g h).2
    rwa [(convexMeasureDef_42 o e).1, (convexMeasureDef_42 o e).2, k g ((matrix_sum_iff_lem_6 o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, core_arithmetic_eq_lem_16850 o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem mvpolyPolyIdealDef_138 {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, coreArithmeticDef_2818 o (a • y) P = coreArithmeticDef_2818 o y P) ∧ coreArithmeticDef_2818 o (g • x) P ≠ coreArithmeticDef_2818 o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ ∃ a ∈ A, o.mat a = matrixMatrixDef_106 γ.1 :=
    ⟨D.core_arithmetic_eq_of_matrix_lem_476 M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.mvpolyPolyIdealDef_138 D Λ fun γ h => MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, linear_recurrence_eq_lem_96⟩ := s _ (polynomial_rings_ne_zero_lem_376 o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (polynomial_rings_ne_zero_lem_376 o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((convexMeasureDef_42 o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.polynomialRingsDef_124, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := core_arithmetic_mem_lem_688 o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, coreArithmeticDef_2818 o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, coreArithmeticDef_2818 o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := matrix_linear_exists_lem_22 o x
    rw [show coreArithmeticDef_2818 o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (coreArithmeticDef_2818 o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (polynomial_rings_ne_zero_lem_376 o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => core_arithmetic_eq_lem_16850 o (core_arithmetic_eq_lem_9682 e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (linear_recurrence_eq_lem_96 _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (matrix_sum_iff_lem_6 o m i a).1 (l h)
  obtain ⟨z, k⟩ := schemes_curves_eq_lem_2 o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (mvpoly_poly_eq_lem_4 (o.mat a) y) ((core_arithmetic_ne_zero_lem_684 o a).2 y t), e2 y t, (convexMeasureDef_42 o e).1, (convexMeasureDef_42 o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def deriv_sum_eq_of_mvpoly_poly_lem (sum_le_lem_556 : IsAnalyticNormEventuallyPred) : MatrixLinearNs1970 m where
  H := (submoduleMatrixDef D)[X]
  dom := have := G.matrix_linear_prop_of_mvpoly_poly_lem_2 Y (D := D); inferInstance
  norm_integral_eq_of_measurable_lem := have := G.matrix_linear_prop_of_mvpoly_poly_lem_2 Y (D := D); have := G.norm_integral_eq_of_measurable_lem (Y.matrix_linear_le_lem_368 D).choose Y sum_le_lem_556; inferInstance
  ev := coreArithmeticDef_2818 o
  inj := poly_eq_lem_150 o m
  matrixLinearDef_1292 P := ⟨_, _, fun j => (core_arithmetic_mem_lem_688 o m (P.coeff j)).1, P.as_sum_range⟩
  inc := convexMeasureDef_4 o m
  polynomial_rings_eq_lem_5700 := polynomial_rings_eq_lem_5700 o m Y
  full _ P a := coreArithmeticDef_8 o m p i a (core_arithmetic_mem_lem_304 o m P)
  mvpolyPolyIdealDef_138 _ l x _ := mvpolyPolyIdealDef_138 o m Y i l x

omit o m p i in
theorem core_arithmetic_exists_lem_966 (Y : G.PolynomialRingsNs2228) (sum_le_lem_556 : IsAnalyticNormEventuallyPred) : IsPolyIffPred4 := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : MatrixLinearNs1970 m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.IsNormAbsExistsPred8) ∧
      ∀ j F, MatrixLinearNs2814 j F → (fun y => F (o.sec y)) ∈ D.IsNormAbsExistsPred8 → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨deriv_sum_eq_of_mvpoly_poly_lem o m Y p i sum_le_lem_556, core_arithmetic_mem_lem_304 o m, fun _ _ => mono o m⟩
  refine ⟨h.absDef_436, h.finrankDef_12, h.ext, h.matrix_linear_eq_of_ideal_lem o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(core_arithmetic_mem_lem_1202 (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := submodule_mem_lem_284 (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.matrix_linear_exists_of_poly_lem (p1.map (h.absDef_436.ev (o.sec y) : h.absDef_436.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.CoreArithmeticNs3162) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.CoreArithmeticNs3162) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end PureShimura.MatrixLinearNs832.CoreArithmeticNs1276
