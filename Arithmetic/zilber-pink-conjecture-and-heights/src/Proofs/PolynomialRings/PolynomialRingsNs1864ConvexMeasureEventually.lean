import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.PolynomialRings.PolynomialRingsNs1864PolynomialRingsEq
import Proofs.ArtinGalois.PolynomialRingsNs1864AbsLeFinrank

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1864
open MvPolynomial ArtinGaloisNs2270 K
variable {F : ℕ → ℕ} (mvpolyPolyDef_976 : CardStruct10) (id : CardStruct106) (fl : IsPolyDiscrFinrankExistsPred2) (f : ∀ R, A 31 R ≤ F R)
theorem convex_measure_eventually_lem_94 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixLinearNs466 a P) (l : a ≤ b) : MatrixLinearNs466 b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem polynomial_rings_le_lem_934 (g : PolynomialRingsNs712 F) (R) : A 31 R ≤ IsCombinatoricsGraphLePred60 F R := (up (j := 22 + 9) le_rfl).trans (core_arithmetic_le_lem_2860.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (core_arithmetic_le_lem_4370 g (by norm_num))))
include mvpolyPolyDef_976 id fl f
theorem ideal_eq_zero_of_mvpoly_poly_lem_2 : C.IsCardSumExistsPred14 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := card_le_of_mvpoly_poly_lem_20 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 15) b) (IsIdealAbsExistsPred n) (S := {P | MatrixLinearNs466 (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | MatrixLinearNs466 (A 15 R) P ∧ aeval ρ P = 0}
  rw [core_arithmetic_le_lem_2860, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := mvpoly_poly_sum_eq_lem_26 (R := A 19 R) mvpolyPolyDef_976 (matrix_linear_mem_of_mvpoly_poly_lem_134 b) (IsIdealAbsExistsPred n) (Fintype.card_sum.trans_le (ad b (IsIdealAbsExistsPred c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => convex_measure_eventually_lem_94 (p i) (IsIdealAbsExistsPred le_rfl), fun i => convex_measure_eventually_lem_94 i.2.1 (up le_rfl)⟩) (convex_measure_eventually_lem_94 q (IsIdealAbsExistsPred le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up core_arithmetic_le_lem_2860.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, convex_measure_eventually_lem_94 (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem polynomial_rings_eq_zero_of_inj_lem_4 : C.IsSchemesCurvesLtPred16 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine IsConvexMeasureLePred s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := card_le_of_mvpoly_poly_lem_20 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 20) b) (up n') (S := {P | MatrixLinearNs466 (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | MatrixLinearNs466 (A 20 R) P ∧ aeval w P = 0}
  rw [core_arithmetic_le_lem_2860, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, MatrixLinearNs466 (A 15 R) P → MatrixLinearNs466 (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ MatrixLinearNs466 (A 20 R) (IsMvpolyPolyDerivEqPred2 P) := fun P a =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_102 (matrix_linear_mem_of_mvpoly_poly_lem_134 b) (IsIdealAbsExistsPred n) a).imp (convex_measure_eventually_lem_94 · core_arithmetic_le_lem_2860.le) (convex_measure_eventually_lem_94 · core_arithmetic_le_lem_2860.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := mvpoly_poly_sum_eq_lem_26 (R := A 23 R) mvpolyPolyDef_976 (matrix_linear_mem_of_mvpoly_poly_lem_134 b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => convex_measure_eventually_lem_94 i.2.1 (up le_rfl))
    ((polynomial_rings_iff_of_mvpoly_poly_lem_104 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)).2 (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (IsAbelianHeightsLePred24 b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (deriv_sum_eq_zero_lem z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (convex_measure_eventually_lem_94 (p c) (IsIdealAbsExistsPred le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (core_arithmetic_le_lem_2860.le.trans (f R)))))))

end PureShimuraBounds.PolynomialRingsNs1864
