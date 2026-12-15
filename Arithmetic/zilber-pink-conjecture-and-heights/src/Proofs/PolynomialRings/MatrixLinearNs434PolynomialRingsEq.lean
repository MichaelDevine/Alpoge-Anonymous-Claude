import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582
import Proofs.PolynomialRings.MatrixLinearNs434MatrixLinearNs1980

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.MatrixLinearNs434
open MvPolynomial PureShimuraBounds.PolynomialRingsNs274
open PureShimura.Z (IsArtinGaloisLtPred22)
open scoped Classical

theorem polynomial_rings_eq_lem_3196 (artinGaloisDef_864 : IsIdealAbsMemPred) (absDef_184 : K.CardStruct106) (he : K.IsMvpolyPolySubmoduleExistsPred20) (matrixMatrixDef_114 : K.IsPolynomialRingsEqPred1502) : IsCoeffNatDegTotDegExistsPred := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := mvpoly_poly_coeff_exists_lem_12 d₁
  obtain ⟨c₂, rfl⟩ := mvpoly_poly_coeff_exists_lem_12 d₂
  have y := artinGaloisDef_864 s κ η I R b n pr
  have abs_lt_lem_418 : ∀ k, ContainsSpecialLinear (A k R) := fun k => le_trans b (matrix_linear_le_lem_576 k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from abs_lt_lem_418 11)
  have l1 := one_le_two.trans l
  have r := matrix_linear_le_lem_576 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have convexMeasureDef_254 : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : diff_deriv_eq_lem ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : diff_deriv_eq_lem ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : diff_deriv_eq_lem ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have matrix_linear_eq_lem_9940 : diff_deriv_eq_lem ℂ (α × (Option S → ℂ)) = diff_deriv_eq_lem ℂ α + diff_deriv_eq_lem ℂ (Option S → ℂ) := Fintype.card_sum
  have matrix_linear_eq_lem_662 : diff_deriv_eq_lem ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = diff_deriv_eq_lem ℂ (α × (Option S → ℂ)) + diff_deriv_eq_lem ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : diff_deriv_eq_lem ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := artin_galois_le_of_nat_deg_lem (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := matrix_linear_exists_lem_1464 R
    have := sqrt_norm_sum_le_lem (tensorPower R)
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940, e2, e1, e0]
    exact le_trans (show _ ≤ tensorPower (tensorPower R) by nlinarith) ((mvpoly_poly_le_lem_174 (k := 2) b).trans (mono_eq_lem_126 (by omega) R))
  have co := MatrixLinearNs1980.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, MatrixLinearNs1980 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, MatrixLinearNs1980 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := MatrixLinearNs1980.matrix_linear_eq_of_mvpoly_poly_lem_274 n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := MatrixLinearNs1980.matrix_linear_eq_of_mvpoly_poly_lem_274 n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have core_arithmetic_ne_zero_lem_70 := MatrixLinearNs1980.mul (n0.trans (polynomial_rings_le_lem_384 28 _)) (l.trans (polynomial_rings_le_lem_384 28 _)) ((x none).mono (polynomial_rings_le_lem_384 28 _)) p1
  have u : ∀ k ≤ 99, tensorPower^[k] (A 11 R) ≤ A 12 R := fun k h => (mvpoly_poly_le_lem_174 (abs_lt_lem_418 11)).trans_eq (core_arithmetic_le_lem_2860 1 11 R)
  have r1 : A 11 R ≤ A 12 R := mono_eq_lem_126 (by omega) R
  have z := MatrixLinearNs1980.mvpoly_poly_eq_lem_20 (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have convexMeasureDef_106 := (Nat.le_add_right _ _).trans (matrix_linear_eq_lem_662.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := polynomial_rings_exists_lem_740 matrixMatrixDef_114 (abs_lt_lem_418 12) (convexMeasureDef_106.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ IsArtinGaloisLtPred22 η ∧ eval p.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 R p.1.1.1) = eval p.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((MatrixLinearNs1980.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((core_arithmetic_ne_zero_lem_70.mono ((Function.iterate_add_apply tensorPower 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [core_arithmetic_le_lem_2860] at D
  have r2 : A 11 R ≤ A (1 + 12) R := mono_eq_lem_126 (by omega) R
  have polynomial_rings_not_lem_24 : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (matrix_linear_eq_lem_9940.ge.trans (convexMeasureDef_106.trans r2))))
  have G := ((absDef_184 α (Option S) _ _ (c₁, c₂) (abs_lt_lem_418 _) ((Nat.le_add_right _ _).trans (matrix_linear_eq_lem_9940.ge.trans (convexMeasureDef_106.trans r2))) polynomial_rings_not_lem_24 D).2 _ (Set.mem_insert _ _)).1
  rw [core_arithmetic_le_lem_2860] at G
  obtain ⟨B, hB⟩ := ideal_exists_of_mvpoly_poly_lem_18 m (T := {x | ∃ y, y ∈ IsArtinGaloisLtPred22 η ∧ eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 R c₂) ≠ 0 ∧ x none * eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 R c₁) = eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ =>
      ⟨eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 R c₁) / eval y (matrix_linear_eq_of_mvpoly_poly_lem_274 R c₂), by rw [← mul_div_assoc, linear_recurrence_eq_lem_320, div_self linear_recurrence_eq_lem_500], by rw [funext linear_recurrence_eq_lem_844]; exact h y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500⟩
  obtain ⟨B, WittSubspaceNs1172, SchemesCurvesNs650⟩ := tensor_liouville_prop_lem_2 (polynomial_rings_not_lem_24.trans (mono_eq_lem_126 (by omega) R)) he (abs_lt_lem_418 _) G none hB
  rw [core_arithmetic_le_lem_2860] at WittSubspaceNs1172
  obtain ⟨Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := mvpoly_poly_coeff_ne_zero_lem_36 WittSubspaceNs1172 SchemesCurvesNs650
  refine ⟨Q', ⟨witt_subspace_eq_lem_336, fun y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => core_arithmetic_exists_lem_1208 _ _ fun linear_recurrence_eq_lem_320 => ⟨y, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ?_, fun _ => rfl⟩⟩, core_arithmetic_exists_lem_182.trans ?_,
    fun i => (matrix_linear_ne_zero_lem_334 i).trans (mono_eq_lem_126 (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 linear_recurrence_eq_lem_320).1)
  · exact ((Nat.le_mul_self _).trans ((sqrt_norm_sum_le_lem _).trans (mvpoly_poly_le_lem_174 (k := 1) (abs_lt_lem_418 _)))).trans ((core_arithmetic_le_lem_2860 1 _ R).trans_le (mono_eq_lem_126 (by omega) R))

end PureShimuraBounds.Z.MatrixLinearNs434
