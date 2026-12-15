import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs40
open MvPolynomial Matrix PureShimuraBounds.ArtinGaloisNs2270 Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem mvpoly_poly_coeff_lt_lem_8 : PolynomialRingsNs1074 ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem complex_analytic_eq_lem_208 (h : PolynomialRingsNs1074 ζ R P) (i : κ) : PolynomialRingsNs1074 ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem complex_analytic_eq_lem_524 (h : PolynomialRingsNs1074 ζ R P) (k : PolynomialRingsNs1074 ζ R' Q) : PolynomialRingsNs1074 ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem complex_analytic_eq_lem_146 (h : PolynomialRingsNs1074 ζ R P) (l : R ≤ R') : PolynomialRingsNs1074 ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem polynomial_rings_eq_lem_4492 (i : κ) : PolynomialRingsNs1074 ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ complex_analytic_eq_lem_208 mvpoly_poly_coeff_lt_lem_8 i
end
theorem complex_analytic_subset_lem_2 (l : ρ ≤ ρ') : MatrixLinearNs1610 ρ a ⊆ MatrixLinearNs1610 ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem core_arithmetic_prop_lem_1676 : ArtinGaloisNs846 a ⊆ MatrixLinearNs1610 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem card_abs_prod_le_lem (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem coreArithmeticDef_34 {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem complex_analytic_eq_lem_432 {φ : V a → V r} (p : ArtinGaloisNs144 ζ R ρ φ) (i : Fin r) : CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := g l
  exact ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun x hx => by simpa only [e x hx] using matrix_linear_ne_zero_lem_334 x hx⟩
theorem complex_analytic_prop_of_card_lem {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, PolynomialRingsNs50 ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ ArtinGaloisNs846 (d i), φ i x = p) : CoreArithmeticNs1474 ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : IsMatrixLinearEqPred1446) (unit : IsAnalyticNormAbsExistsPred) (IsSumZmodLePred8 : IsAnalyticNormLePred) (ref : IsNormLePred34) (ord : IsContNormAbsExistsPred) (L : PolynomialRingsNs1454 ζ F) (B : ContainsSpecialLinear R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (IsIdealAbsExistsPred le_rfl).trans (h.L.matrixLinearDef_1292.le y)) l R)
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (j : ℕ) : ContainsSpecialLinear (F^[j] R) := h.le (j := 0) h.B
theorem matrix_linear_le_lem_32 {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.matrixLinearDef_1292.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : ArtinGaloisNs2186 k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.matrix_linear_mem_of_mvpoly_poly_lem_134 j)
theorem matrix_linear_eq_lem_6810 (p : ArtinGaloisNs144 ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (MatrixLinearNs1610 ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem artinGaloisDef_58 (p : ArtinGaloisNs144 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : ArtinGaloisNs144 ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem core_arithmetic_eq_lem_154 (p : PolynomialRingsNs50 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : PolynomialRingsNs50 ζ (F^[k] R) ρ φ := ⟨h.artinGaloisDef_58 p.1 l, p.2⟩
theorem mvpoly_poly_eq_lem_10 (p : PolynomialRingsNs50 ζ (F^[j] R) ρ φ) (q : PolynomialRingsNs50 ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (MatrixLinearNs1610 ρ' a') (MatrixLinearNs1610 ρ a)) : PolynomialRingsNs50 ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.matrix_linear_eq_lem_6810 p.1 _ (m hx)).differentiableAt (h.matrix_linear_eq_lem_6810 q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem IsMvpolyPolyCoeffNeZeroPred {r' : ℕ} (p : ArtinGaloisNs144 ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (MatrixLinearNs1610 ρ a)) (z : ∀ i, PolynomialRingsNs1074 ζ 9 (P i))
    (e : ∀ x ∈ MatrixLinearNs1610 ρ a, ∀ i, (convex_measure_eq_lem_120 (P i) (φ x)).eval (f x i) = 0 ∧ (convex_measure_eq_lem_120 (P i) (φ x)).derivative.eval (f x i) ≠ 0) : ArtinGaloisNs144 ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨complex_analytic_eq_lem_146 (z i) (le_trans (by decide) (h.matrix_linear_mem_of_mvpoly_poly_lem_134 j)), fun x hx => e x hx i⟩
theorem sum_iff_lem (p : CoreArithmeticNs1474 ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : CoreArithmeticNs1474 ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.core_arithmetic_eq_lem_154 (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem polynomial_rings_eq_lem_4 {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, PolynomialRingsNs50 ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, CoreArithmeticNs1474 ζ (F^[j] R) (ArtinGaloisNs846 (d i)) fun a ψ => MapsTo ψ (MatrixLinearNs1610 1000 a) (MatrixLinearNs1610 ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ ArtinGaloisNs846 (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (MatrixLinearNs1610 1000 a) (MatrixLinearNs1610 ρ (d i)) → W i a ψ → ∀ x ∈ ArtinGaloisNs846 a, ψ x = z →
      Q a (χ i ∘ ψ)) : CoreArithmeticNs1474 ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine complex_analytic_prop_of_card_lem (ι := Σ i, Fin (n i)) (h.matrix_linear_le_lem_32 (le_trans ?_ (core_arithmetic_le_lem_90 (j := 0) (h.matrix_linear_mem_of_mvpoly_poly_lem_134 j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.mvpoly_poly_eq_lem_10 (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem nat_deg_exists_lem_2 (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.matrix_linear_mem_of_mvpoly_poly_lem_134 j))
theorem IsCoreArithmeticEqPred2 (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.nat_deg_exists_lem_2 j))).2 (h.nat_deg_exists_lem_2 j)]
theorem IsSubmoduleAbsExistsPred20 (l : a ≤ F^[j] R) : CoreArithmeticNs1474 ζ (F^[4 + (3 + j)] R) (ArtinGaloisNs846 a) fun a' ψ => MapsTo ψ (MatrixLinearNs1610 1000 a') (MatrixLinearNs1610 (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ MatrixLinearNs1610 1000 a', ∀ y ∈ MatrixLinearNs1610 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (MatrixLinearNs1610 (1 + 1 / F^[j] R) a) →
      (∀ z ∈ MatrixLinearNs1610 (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.polynomial_rings_eq_lem_4 (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.core_arithmetic_eq_lem_154 (h1 i).1) (fun i a ψ => MapsTo ψ (MatrixLinearNs1610 1000 a) (MatrixLinearNs1610 2 (d i)) ∧
    ∀ x ∈ MatrixLinearNs1610 1000 a, ∀ y ∈ MatrixLinearNs1610 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.sum_iff_lem (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (complex_analytic_subset_lem_2 ((h.IsCoreArithmeticEqPred2 _).trans (by norm_num))), m.1.mono_right (complex_analytic_subset_lem_2 (h.IsCoreArithmeticEqPred2 _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : MatrixLinearNs1610 3 (d i) ⊆ MatrixLinearNs1610 1000 (d i) := complex_analytic_subset_lem_2 (by norm_num)
  have e1 := h.IsSumZmodLePred8 _ (q ∘ χ i) _ ((n.comp (h.matrix_linear_eq_lem_6810 (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.matrix_linear_le_lem_32 (core_arithmetic_le_lem_90 (h.matrix_linear_mem_of_mvpoly_poly_lem_134 (1 + j)) (IsAbelianHeightsLePred24 (h.matrix_linear_mem_of_mvpoly_poly_lem_134 _) (by decide))
    (core_arithmetic_le_lem_90 (j := 0) (h.matrix_linear_mem_of_mvpoly_poly_lem_134 _) (h1 i).1.1.1 (h.le le_rfl)))
  have matrix_linear_eq_lem_9940 : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have matrix_linear_eq_lem_662 := h.nat_deg_exists_lem_2 (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs40
