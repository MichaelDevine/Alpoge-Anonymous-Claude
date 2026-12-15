import Proofs.PolynomialRings.PolynomialRingsNs120CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs248MvpolyPolyMvpoly
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs248
open MvPolynomial PolynomialRingsNs274
open scoped Classical

theorem proj : FinrankMeasurableSubmoduleStruct := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.polynomial_rings_le_lem_388 (j := 1) b (le_trans (by nlinarith) (sqrt_norm_sum_le_lem R))
  have z := q.polynomial_rings_prop_of_card_lem_32 o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ tensorPower^[3] (tensorPower^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.polynomial_rings_le_lem_388 (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply tensorPower 3 3 _).ge)
  have v := u.trans (polynomial_rings_le_lem_384 3 _)
  generalize tensorPower^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ tensorPower (tensorPower (tensorPower L)), x ≤ F^[2] R := w
  have matrix_linear_mem_lem_1776 := fun i => (z.coeff_eq_lem_6 i).mono le_rfl (matrix_linear_exists_lem_1464 L)
  have matrix_linear_ne_zero_lem_38 := fun i => ((z.mvpoly_poly_eq_of_computable_lem none).coeff_eq_lem_6 i).mono le_rfl (tensor_liouville_le_lem_8 le_rfl (show R ≤ L by omega))
  have d : (convex_measure_eq_lem_120 Q p).degree = (convex_measure_eq_lem_120 Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, poly_coeff_nat_deg_le_lem_18, poly_coeff_nat_deg_le_lem_18, Ne, Ne,
      h _ ((matrix_linear_mem_lem_1776 i).deriv_coeff_abs_mem_lem (o.le 2 R) (w _ ((matrix_linear_exists_lem_1464 _).trans (matrix_linear_exists_lem_1464 _))))])
  have n : convex_measure_eq_lem_120 Q p = 0 ↔ convex_measure_eq_lem_120 Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : convex_measure_eq_lem_120 Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, PolynomialRingsNs1074 ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → convex_measure_eq_lem_120 Q x ≠ 0 → convex_measure_eq_lem_120 Q y ≠ 0 →
      ∀ k ≤ R, (convex_measure_eq_lem_120 Q x).roots.toFinset.card ≤ k → (convex_measure_eq_lem_120 Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := mvpoly_poly_deriv_exists_lem_22 Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ tensorPower L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (matrix_linear_exists_lem_1464 L)
    simp only [convex_measure_prop_of_coprime_lem] at e n n' ⊢
    exact matrix_linear_prop_of_matrix_lem (PolynomialRingsNs1146 ζ R (tensorPower L)) .mvpoly_poly_eq_lem_20 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 (e x) (e y) (fun M m => h _ ((PolynomialRingsNs1146.det m).deriv_coeff_abs_mem_lem
      (w _ ((tensor_liouville_le_lem_8 c (le_trans (by omega) (matrix_linear_exists_lem_1464 L))).trans (matrix_linear_exists_lem_1464 _)))
      (w _ (tensor_liouville_le_lem_8 ((Nat.factorial_le c).trans (polynomial_rings_le_lem_838 _)) (artin_galois_le_of_nat_deg_lem (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (convex_measure_eq_lem_120 Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((poly_deg_nat_deg_le_lem Q x).trans q.deg_ne_lem))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem mvpoly_poly_norm_exists_lem_22 : IsComplexAnalyticExistsPred18 := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, MatrixLinearNs466 R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := mvpoly_poly_card_iff_lem_4 (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (PolynomialRingsNs1074.supp_coeff_mem_of_mvpoly_poly_lem_124 (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem combinatorics_graph_le_lem_2022 : IsComplexAnalyticLePred := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ tensorPower^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := mvpoly_poly_le_lem_174 (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast ArtinGaloisNs2270.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((sqrt_norm_sum_le_lem x).trans (submodule_abs_le_lem_32 h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => ArtinGaloisNs2270.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred (l.trans le_add_self), fun i => (K.MatrixLinearNs2644.norm_le_lem_130 R _ (a i)).1.trans (g 0 R (le_add_self.trans (polynomial_rings_le_lem_384 _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold ContainsSpecialLinear at b; omega
  have q := (polynomial_rings_prop_of_mvpoly_poly_lem_34 (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_1476 (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact polynomial_rings_le_of_abs_lem_8 ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.MatrixLinearNs2644.norm_le_lem_130 _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs248
