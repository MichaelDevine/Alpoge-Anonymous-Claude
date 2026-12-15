import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsNs546
import Proofs.CoreArithmetic.MatrixLinearNs1352SumEq844
import Proofs.MatrixLinear.MatrixLinearNs1352MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix Finset PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 MvPowerSeries

def Q (m : ℕ) (B : ℝ) (j : ℕ) : ℂ → Prop := ArtinGaloisNs2100 ((2 * m + 3) ^ j * B)
theorem polynomial_rings_le_lem_1934 {m : ℕ} {B : ℝ} (h : m + 1 ≤ B) : PolynomialRingsNs546 m (Q m B) := by
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have l : ∀ j : ℕ, B ≤ (2 * m + 3) ^ j * B := fun j => le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  have up : ∀ {i j a}, Q m B i a → i ≤ j → Q m B j a := fun u e =>
    card_eq_lem_560 u (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by linarith))
  refine ⟨up, fun {ι j} s f c u => ?_, fun {j _ _} u v => card_eq_lem_560 (core_arithmetic_eq_lem_16788 u v) ?_, fun {j _ _} u v => up (card_eq_lem_560 (artin_galois_mem_lem_490 u v) ?_) (j + 1).le_succ,
    matrix_linear_eq_lem_13628, fun j z u => matrix_linear_eq_lem_3742 ⟨isIntegral_algebraMap, fun σ => ?_⟩ (by linarith [l j])⟩
  · have : ArtinGaloisNs2100 (2 * s.card * ((2 * m + 3) ^ j * B)) (∑ i ∈ s, f i) := by
      clear c
      induction s using Finset.cons_induction with
      | empty => exact matrix_linear_eq_lem_3742 W.MatrixLinearNs852.mvpoly_poly_eq_lem_20 (by simp)
      | cons a s n ih =>
        rw [sum_cons, card_cons, Nat.cast_succ]
        exact card_eq_lem_560 (core_arithmetic_eq_lem_16788 (u a (mem_cons_self _ _)) (ih fun i v => u i (mem_cons_of_mem v))) (by linarith [l j])
    refine card_eq_lem_560 this ?_
    rw [pow_succ', mul_assoc _ _ B]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_le (α := ℝ)).2 c]) (by linarith [l j])
  · rw [pow_succ', mul_assoc]; nlinarith [l j]
  · rw [pow_succ', mul_assoc]; nlinarith [l j]
  · rw [map_intCast, Complex.norm_intCast]
    have : |(z : ℝ)| ≤ m + 1 := by exact_mod_cast u
    linarith [l j, Real.add_one_le_exp ((2 * m + 3) ^ j * B)]
variable {m : ℕ} {P : ℕ → ℂ → Prop} (F : PolynomialRingsNs546 m P)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {K N} {g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N} {d J R n : ℕ} {x : g.R →+* ℂ}
  {ψ : g.R →+* MvPowerSeries (Fin d) ℂ} {W : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin d) ℂ)}
theorem log_card_sum_le_lem (f : LinearRecurrenceNs106 s g x ψ W) (i r) : pderiv i (ψ r) = ∑ b, pderiv i (ψ (g.t b)) * ψ (g.d b r) := by
  have := g.dom
  have := x.charZero
  let Δ : g.R →+ MvPowerSeries (Fin d) ℂ := .mk' (fun r => pderiv i (ψ r) - ∑ b, pderiv i (ψ (g.t b)) * ψ (g.d b r)) fun a b => by
    simp only [map_add, mul_add, sum_add_distrib]; ring
  have l : ∀ a b, Δ (a * b) = ψ a • Δ b + ψ b • Δ a := fun a b => by
    simp only [Δ, AddMonoidHom.mk'_apply, map_mul, map_add, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, mul_sub, mul_sum,
      mul_left_comm]
    ring
  refine sub_eq_zero.1 (artin_galois_eq_zero_lem_220 g.measurableDef_2.formallyUnramified ψ Δ l (fun p => ?_) r)
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p, mvpolyPolyDef_182, e⟩ := (NumberField.RingOfIntegers.isIntegral a).map g.o.toIntAlgHom
    have := fun b => mvpoly_poly_tot_deg_le_lem_236 (g.d b) _ p (Nat.lt_succ_self _) mvpolyPolyDef_182.ne_zero e
    simp_all [Δ, f.pt.2]
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | mul_X p j a => rw [map_mul, l, a]; simp [Δ, g.dt]
variable (core_arithmetic_iff_lem_206 : ∀ j z, P j z → P j z⁻¹) (matrix_linear_le_lem_2338 : s.s.N ≤ m ∧ ∀ i a b, |s.H.L.c i a b| ≤ m)
include F core_arithmetic_iff_lem_206 matrix_linear_le_lem_2338
theorem polynomial_rings_eq_of_mvpoly_poly_lem_560 (c : s.s.N.factorial ≤ m) (b) : P (2 * s.s.N + 9) (algebraMap ℚ ℂ ((schemes_curves_eq_lem_1142 s).h b)) := by
  have G := matrix_linear_eq_zero_lem_1086 s
  have i : ∀ i a b, P 0 (s.H.L.c i a b) := fun i a b => F.int _ ((matrix_linear_le_lem_2338.2 i a b).trans (by omega))
  have k : ∀ a b, P 4 (matrix_linear_mem_lem_2370 s.H.L ℂ a b) := fun a b => by
    simpa [matrix_linear_mem_lem_2370, trace, mul_apply] using F.sum univ ((card_fin _).trans_le matrix_linear_le_lem_2338.1) fun z _ => F.sum_eq_lem_42 matrix_linear_le_lem_2338.1 (i a z) fun y => i b y z
  have t : ∀ a, P 4 ((matrix_linear_mem_lem_2370 s.H.L ℂ *ᵥ G.h) a) := fun a => by
    rw [show (matrix_linear_mem_lem_2370 s.H.L ℂ *ᵥ G.h) a = ((s.H.L.c a).map Int.cast * ad s.H.L ℂ G.h).trace by
      simp [matrix_linear_mem_lem_2370, ad, mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm, ← Matrix.map_mul_intCast, trace, Matrix.sum_apply]
      exact sum_comm, G.linear_recurrence_eq_lem_392]
    simpa [PolynomialRingsNs1498, trace] using F.up (F.sum_eq_lem_42 matrix_linear_le_lem_2338.1 (fun z => i a z z) fun z => F.int 0 ((G.w z).trans (by omega))) (Nat.le_succ _)
  have := F.mul (core_arithmetic_iff_lem_206 _ _ (F.det c k)) (F.det (M := (matrix_linear_mem_lem_2370 s.H.L ℂ).updateCol b (matrix_linear_mem_lem_2370 s.H.L ℂ *ᵥ G.h)) c fun y z => by
    rw [updateCol_apply]; split_ifs
    exacts [t y, k y z])
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ G.k.ne_zero, ← (schemes_curves_eq_lem_1142 s).abs_eq_zero_lem_232 _ G] at this
  exact F.up this (by omega)
theorem small (c : 16 ≤ m) (h : ∀ i, T 4 0 P (W i)) : (∀ i j, P 18 (M₁ W i j)) ∧ ∀ i j, P 18 (M₂ W i j) := by
  have U := polynomial_rings_eq_lem_5972 (σ := Fin d) (k := 3) F (by omega)
  have b := U.ad (j := 0) matrix_linear_le_lem_2338 (v := -W) fun x => U.neg ((h x).le (by omega))
  refine ⟨fun z y => ?_, fun z y => U.up (U.mul (j := 1) (coeff_deg_eq_zero_lem_6 F y.2.1 F.mvpoly_poly_eq_lem) (deriv_coeff_eq_lem_26 F (by omega) y.1 (h z.1.1))) (j := 9) (by omega) _ z.2.2⟩
  have := U.add (U.up (U.add (U.one' z.1.1 y) (b z.1.1 y)) (by omega)) (U.mul (j := 6) (coeff_deg_eq_zero_lem_6 F 0 (core_arithmetic_iff_lem_206 _ _ (F.polynomial_rings_eq_of_mvpoly_poly_lem_4 (n := 2) _ (by omega))))
    (U.sum_eq_lem_42 matrix_linear_le_lem_2338.1 (b z.1.1) fun x => b x y)) _ z.2.2
  rwa [show monomial 0 ((2 : ℕ) : ℂ)⁻¹ = Ring.inverse 2 from (left_inv_eq_right_inv ((matrix_linear_eq_zero_lem_1086 s).map MvPowerSeries.C).IsCoreArithmeticEqPred2 (by
    rw [← map_ofNat MvPowerSeries.C 2]; exact (map_mul _ _ _).symm.trans (by simp))).symm, ← mul_apply, ← sq] at this
theorem polynomial_rings_prop_of_mvpoly_poly_lem_186 (c : s.s.N.factorial ≤ m) (c1 : 2 ^ (J + 1) ≤ m) (c2 : (R + 1) ^ n ≤ m) (matrix_linear_eq_lem_12938 : s.s.N ≤ R) (combinatoricsGraphDef_634 : R ≤ m) {υ : Fin n → g.R}
    {E : g.R → Prop} (hE : ∀ a, E a → ∃ p : MvPolynomial (Fin n) ℤ, (p.totalDegree ≤ R ∧ ∀ μ, |p.coeff μ| ≤ R) ∧ a = MvPolynomial.aeval υ p)
    (pr : ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, E (g.d b (υ i))) ∧ ∀ i, E (g.A b i)) (f : LinearRecurrenceNs106 s g x ψ W) (hx : ∀ i, P 0 (x (υ i)))
    (hf : ∀ i, T (J + 1) 0 P (ψ (g.f i))) (i) : T (J + 1) (2 * ((J + 2) * (2 * R + 13))) P (W i) := by
  have combinatoricsGraphDef_290 : ∀ {k}, k ≤ J + 1 → 2 ^ k ≤ m := fun e => (Nat.pow_le_pow_right two_pos e).trans c1
  have U := fun {k} e => polynomial_rings_eq_lem_5972 (σ := Fin d) (k := k) F (combinatoricsGraphDef_290 e)
  have polynomial_rings_prop_lem_1164 : s.s.m ≤ m := le_trans (by simpa using Fintype.card_le_of_injective _ (Subtype.val_injective.comp s.s.low.injective)) matrix_linear_le_lem_2338.1
  have t : ∀ {k}, k + 1 ≤ J + 1 → ∀ l i b, T k (2 * (l + 1)) P (pderiv i (ψ (g.t b))) := fun e l i b => (pr b).1.elim fun y q =>
    (U (by omega)).up (i := 1) (deriv_coeff_eq_lem_26 F (combinatoricsGraphDef_290 (by omega)) i (q ▸ (hf y).le e)) (by omega)
  have e : ∀ {k l a}, k ≤ J + 1 → E a → (∀ i, T k (2 * l) P (ψ (υ i))) → T k (2 * (l + 2 * R + 1)) P (ψ a) := fun e u h => by
    obtain ⟨p, v, rfl⟩ := hE _ u
    rw [MvPolynomial.map_aeval]
    exact (U e).ev _ v.1 (by rwa [Fintype.card_fin]) (fun μ => eq_intCast (ψ.comp _) (p.coeff μ) ▸ (U e).int _ ((v.2 μ).trans (by omega))) h
  have h1 : ∀ k ≤ J + 1, ∀ i, T k (2 * (k * (2 * R + 5))) P (ψ (υ i)) := fun k => by
    induction k with
    | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun l i => (U l).up (i := k * (2 * R + 5) + 2 * R + 1 + 3 + 1) (polynomial_rings_eq_zero_of_deriv_coeff_lem F (combinatoricsGraphDef_290 (by omega)) core_arithmetic_iff_lem_206
        (F.up (show P 0 (constantCoeff _) from (f.pt.1 _).symm ▸ hx i) (Nat.zero_le _)) fun y => ?_) (by rw [add_one_mul]; omega)
      rw [log_card_sum_le_lem f]
      exact (U (by omega)).sum_eq_lem_42 polynomial_rings_prop_lem_1164 (t l _ y) fun b => e (by omega) ((pr b).2.1 i) (ih (by omega))
  obtain ⟨Y, MatrixLinearNs1718, WittSubspaceNs1126, ComplexAnalyticNs164⟩ := f.has_deriv_eq_lem_8
  have IsPolynomialRingsExistsPred146 : ∀ a b, coeff 0 (Y a b) = (1 : CoreArithmeticNs1920 _ ℂ) a b := congrFun₂ MatrixLinearNs1718
  obtain ⟨L, hL⟩ : ∃ L, L = (J + 1) * (2 * R + 5) + 2 * R := ⟨_, rfl⟩
  have h2 : ∀ k ≤ J + 1, ∀ a b, T k (2 * (L + 7 + 4 * k)) P (Y a b) := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun l a b => polynomial_rings_eq_zero_of_deriv_coeff_lem (j := 2 * (L + 7 + 4 * k + 3)) F (combinatoricsGraphDef_290 (by omega)) core_arithmetic_iff_lem_206 (IsPolynomialRingsExistsPred146 a b ▸ F.one' a b) fun y => ?_
      rw [show pderiv y (Y a b) = _ from congrFun₂ (ComplexAnalyticNs164 (pderiv y)) a b]
      refine (U (by omega)).sum_eq_lem_42 matrix_linear_le_lem_2338.1 (fun z => (U (by omega)).up ((U (by omega)).ad (j := L + 1 + 3) matrix_linear_le_lem_2338 (fun c => ?_) a z) (by omega))
        fun z => ih (by omega) z b
      rw [Finset.sum_apply]
      exact (U (by omega)).sum_eq_lem_42 polynomial_rings_prop_lem_1164 (t l _ y) fun b => (hL ▸ e le_rfl ((pr b).2.2 c) (h1 _ le_rfl)).le (by omega)
  have G := (schemes_curves_eq_lem_1142 s).map ((MvPowerSeries.C (σ := Fin d)).comp (algebraMap ℚ ℂ))
  suffices h : ∀ k ≤ J + 1, ∀ a, T k (2 * (L + 8 + 8 * k)) P (W a) from (U le_rfl).up (h _ le_rfl i) (by nlinarith)
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro l a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · exact (by_contra fun z => w (f.low.1 a z).1 : W a = 0) ▸ (U l).mvpoly_poly_eq_lem_20
    rw [sum_eq_lem_844 G ((schemes_curves_eq_lem_1142 s).abs_eq_zero_lem_232 (MvPowerSeries.C.comp (algebraMap ℚ ℂ)) G) f.low.1 WittSubspaceNs1126 w]
    have y : ∀ b, T (k + 1) (2 * (L + 12 + 8 * k)) P (Y a b - (1 : CoreArithmeticNs1920 _ _) a b) := fun b => by
      rw [sub_eq_add_neg]; exact (U l).up ((U l).add (h2 _ l a b) ((U l).neg ((U l).one' a b))) (by omega)
    refine (U l).neg ((U l).up ((U l).add (j := L + 12 + 8 * k + 2 + 1) ((U l).up ((U l).sum_eq_lem_42 matrix_linear_le_lem_2338.1 (h2 _ l a) fun b => coeff_deg_eq_zero_lem_6 F 0
      (F.up (polynomial_rings_eq_of_mvpoly_poly_lem_560 F core_arithmetic_iff_lem_206 matrix_linear_le_lem_2338 c b) (show _ ≤ 2 * (L + 7 + 4 * (k + 1)) by omega))) (by omega)) ((U l).sum _ ((card_fin _).trans_le matrix_linear_le_lem_2338.1) fun b _ ν v => ?_)) (by omega))
    exact F.up (polynomial_rings_eq_of_coeff_lem_10 F (combinatoricsGraphDef_290 (by omega)) (y b) (by rw [map_sub, IsPolynomialRingsExistsPred146, sub_eq_zero]; simp [one_apply, apply_ite])
      ((U (by omega)).up (ih (by omega) b) (by omega)) ν v) (by omega)

end PureShimuraBounds.CoreArithmeticNs3352
