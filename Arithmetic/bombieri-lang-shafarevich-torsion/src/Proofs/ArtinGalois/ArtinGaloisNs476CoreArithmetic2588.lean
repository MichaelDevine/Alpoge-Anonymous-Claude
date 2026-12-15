import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.ArtinGaloisNs476ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs476
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → Algebra.trdeg k K = n → GeneralType k K → ConvexMeasureSitesNs k K m
theorem core_arithmetic_prop_lem_2588 (sub : IsMatrixLinearEqPred912) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (tow : IsSurjExistsPred2) [CharZero k] [IsScalarTower k F K] [Algebra ArtinGaloisStruct462 k] (q : ArtinGaloisNs ArtinGaloisStruct462 k) {z : σ → K} (f : ArtinGaloisNs1316 z D)
    (mvpoly_poly_eq_zero_of_prime_val_lem : CoreArithmeticNs184 k K) (gt : GeneralType k K) (g : CoreArithmeticNs184 F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : MatrixLinearNs2108 F D μ) :
    ConvexMeasureSitesNs k K (2 * μ + 2) ∨ MatrixLinearNs2444 F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, polynomial_rings_lt_lem_158, N, MatrixLinearNs996, h_mem_hyp_2182, B⟩ := B
  letI : Algebra ArtinGaloisStruct462 F := ((algebraMap k F).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 k F := .of_algebraMap_eq fun _ => rfl
  have := submoduleDef_248 k F
  have T := tow k F K q f.fg mvpoly_poly_eq_zero_of_prime_val_lem σ z D (2 * μ + 1) w f polynomial_rings_lt_lem_158 (matrix_linear_subset_lem_60 (((matrix_linear_mem_lem_244 k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (matrix_linear_le_lem_2440 _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have diffOnDiffProdDef : GeneralType F K := sub k F K K (.id k K) gt (ArtinGaloisNs.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (matrix_linear_eq_lem_3274 B)) g e diffOnDiffProdDef) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (complex_analytic_eq_lem_4 _ _)
end
theorem tac_step_30 (sub : IsMatrixLinearEqPred912) (box : IsFinrankSubmoduleExistsPred8) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (matrix_linear_eq_lem_10882 : IsCardAbsIffPred8) (tow : IsSurjExistsPred2) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra ArtinGaloisStruct462 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), ArtinGaloisNs ArtinGaloisStruct462 k → ArtinGaloisNs1316 z D → CoreArithmeticNs184 k K → GeneralType k K →
    CoreArithmeticNs184 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, MatrixLinearNs2108 F D μ → MatrixLinearNs2444 F D d μ → ∃ l > 0, l ≤ C * μ ∧ ConvexMeasureSitesNs k K l := by
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_2390 box matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f mvpoly_poly_eq_zero_of_prime_val_lem gt g d core_arithmetic_eq_lem_10620 deriv_norm_integral_le_lem_2 e μ core_arithmetic_ne_zero_lem_264 B L => ?_⟩
    obtain ⟨E, IsPolynomialRingsExistsPred178, ⟨d', mvpoly_poly_det_exists_lem_2, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ deriv_norm_integral_le_lem_2 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : MatrixLinearNs2108 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases core_arithmetic_prop_lem_2588 sub matrix_linear_mem_lem_244 tow q f mvpoly_poly_eq_zero_of_prime_val_lem gt IsPolynomialRingsExistsPred178 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, convexMeasureDef_642, t, r⟩ := hC k E K σ z D q f mvpoly_poly_eq_zero_of_prime_val_lem gt IsPolynomialRingsExistsPred178 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le core_arithmetic_ne_zero_lem_264 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, convexMeasureDef_642, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem abs_exists_lem_264 : UniformBounds.IsPolynomialRingsEqPred1578 := fun matrixLinearDef_1116 sub box matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 tow artin_galois_prop_of_mvpoly_poly_lem_186 polynomial_rings_prop_lem_952 n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => matrix_linear_eq_lem_8472 matrix_linear_eq_lem_10882 (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := tac_step_30 sub box matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := polynomial_rings_prop_lem_952 n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ ConvexMeasureSitesNs k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (matrixLinearDef_1116 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (matrix_linear_eq_lem_10882 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (matrix_linear_eq_lem_10882 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨convexMeasureDef_642, lv⟩, mvpolyPolySumDef_62⟩ : ∃ l, (0 < l ∧ ConvexMeasureSitesNs k K l) ∧ ∀ l', 0 < l' ∧ ConvexMeasureSitesNs k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := deriv_val_exists_of_mvpoly_poly_lem _ (artin_galois_prop_of_mvpoly_poly_lem_186 k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ CombinatoricsGraphNs470 D l := submodule_iff_lem_30.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _))
  have b : ∀ i, z i * u ∈ CombinatoricsGraphNs470 D l := fun i => submodule_iff_lem_30.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (val_le_lem_190 _ _ i) (val_le_lem_114 _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases card_le_of_mvpoly_poly_lem_20 (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (matrix_linear_eq_lem_10882 k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (matrix_linear_le_lem_166 a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact matrix_linear_le_lem_166 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact matrix_linear_le_lem_166 (b _) hs) (matrix_linear_le_lem_2440 _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, convexMeasureDef_642, l, convexMeasureDef_642, Nat.le_mul_of_pos_left _ Q.succ_pos, (matrix_linear_mem_lem_244 k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [artinGaloisDef_56, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (mvpolyPolySumDef_62 l' ⟨p0, p2⟩).trans p1
    exact matrix_linear_eq_lem_8472 matrix_linear_eq_lem_10882 lv ((Nat.dvd_factorial convexMeasureDef_642 (by nlinarith)).mul_left _) pos
  · refine matrix_linear_eq_lem_8472 matrix_linear_eq_lem_10882 (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end UniformBounds.ArtinGaloisNs476
