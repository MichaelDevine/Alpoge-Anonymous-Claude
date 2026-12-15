import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsExists

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs768
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H PureShimura.H.PolynomialRingsNs2178
open CoreArithmeticNs1418 hiding polynomial_rings_eq_lem_1320
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260 mvpolyPolyDef_766 mvpoly_poly_mem_lem_118 polynomial_rings_mem_of_mvpoly_poly_lem_4
attribute [local irreducible] CoreArithmeticNs1418.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : mvpolyPolyDef_588 T →+* ℂ} {S : Fin m → ℂ}

theorem det_norm_le_of_matrix_card_lem {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem finrank_le_lem_122 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) : (X + 1) * X ≤ E 1 X := abelian_heights_eq_lem_14 hX
theorem finrank_le_lem_10 (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    deg_ne_lem T (N * ξ i) ≤ Module.finrank (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := polynomial_rings_finite_lem_2 (K := CoreArithmeticNs98 T) ξ
  have q := IntermediateField.subset_adjoin (CoreArithmeticNs98 T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ) = F at *
  exact det_norm_le_of_matrix_card_lem (K := CoreArithmeticNs98 T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem polynomial_rings_eq_lem_2678 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (M : ArtinGaloisNs80 S X Z T ξ ev N) (i : Fin m) : CoreArithmeticNs3798 T (N * ξ i) (E 1 X) :=
  CoreArithmeticNs3798.mono (abs_sum_mem_lem_6 (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (finrank_le_lem_10 M.basis i) M.rank)) (finrank_le_lem_122 hX)
theorem mvpoly_poly_eq_lem_504 (M : ArtinGaloisNs80 S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, PolynomialRingsNs220.PolynomialRingsNs8 f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, coeff_tot_deg_eq_of_mvpoly_poly_lem_12 _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem polynomial_rings_le_lem_1406 {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (matrix_linear_le_lem_1746 1 h).trans ((abs_le_lem_1444 _ _ _).trans_le (core_arithmetic_le_lem_5820 ?_ _))
  rw [mul_add_one]; omega
theorem polynomial_rings_eq_zero_lem_146 {k : ℕ} (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (M : ArtinGaloisNs80 S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : CoreArithmeticNs3798 T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  matrix_linear_mem_of_mvpoly_poly_lem_142 ((hX.E 1).E i) (polynomial_rings_le_lem_1684 M.indep (by rw [abs_le_lem_1444, abs_le_lem_1444]; exact core_arithmetic_le_lem_5820 (by omega) _)) a h
theorem polynomial_rings_exists_of_mvpoly_poly_lem_34 {s : κ → ℂ} {ξ : κ → L} (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (hT : IsTranscendenceBasis ℚ T) (MatrixLinearNs996 : 0 < N) (WittSubspaceWeightNs10 : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, CoreArithmeticNs3798 T (N * ξ i) X) (matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ i, ∃ f : MvPolynomial κ ℤ, PolynomialRingsNs220.PolynomialRingsNs8 f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, CoreArithmeticNs3798 T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, CoreArithmeticNs3798 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ HeightGap s G pt X Z := by
  obtain ⟨j, hj⟩ := card_mem_lem_36 hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (mvpolyPolyDef_146 ξ).range := fun i => let ⟨f, _, b⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, CoreArithmeticNs3798 ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 i
    rw [← b]; exact poly_nat_deg_eq_lem_34 hX a
  have rel : ∀ f : MvPolynomial κ ℤ, PolynomialRingsNs220.PolynomialRingsNs8 f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    sum_eq_lem_20 hX (fun a h => g' a (((h.up 1).up 1).up 1)) c MatrixLinearNs996 WittSubspaceWeightNs10 int
  have alg : ∀ P : MvPolynomial κ ℂ, PolynomialRingsNs8 X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    mvpoly_poly_ne_zero_lem_258 hX c MatrixLinearNs996 WittSubspaceWeightNs10 int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, MatrixLinearNs996, fun i => (int i).matrixLinearDef_44, p1⟩, ev, rfl, ⟨r1, WittSubspaceWeightNs10⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem abelian_heights_eq_lem_3072 : IsArtinGaloisExistsPred130 := by
  intro κ _ s k R hR c
  replace hR : CoreArithmeticNs1418.ContainsSpecialLinear R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, core_arithmetic_eq_lem_13686, h_step_hyp_16072, IsArtinGaloisExistsPred550, M⟩ := polynomial_rings_exists_lem_274 _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono h_step_hyp_16072
  have b : 2 ^ X ≤ E 1 X := matrix_linear_prop_of_surj_lem_4 h₀ (Le.pow (j := 97) .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl))
  have l := h_step_hyp_16072.trans (core_arithmetic_le_lem_4468 1 X)
  have CoreArithmeticNs2568 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [abs_le_lem_1444]
  obtain ⟨G, pt, q, g⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_34 (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (core_arithmetic_eq_lem_13686.trans (c.trans l))
    (c.trans l) (fun i => polynomial_rings_eq_lem_2678 h₀ M (e i)) (fun i => (mvpoly_poly_eq_lem_504 M e i).imp fun _ h => ⟨polynomial_rings_eq_lem_1320 h.1 (core_arithmetic_le_lem_4468 1 X), h.2⟩)
    (_root_.funext fun i => (M.mvpoly_poly_eq_lem_994 (e i)).trans (congrArg s (e.symm_apply_apply i))) (polynomial_rings_eq_zero_lem_146 h₀ M (Nat.le_add_right k 5))
    fun a h => polynomial_rings_eq_zero_lem_146 h₀ M (i := 4) (by omega) a (h.mono CoreArithmeticNs2568.le)
  exact ⟨G, pt, _, l, polynomial_rings_le_lem_1406 c IsArtinGaloisExistsPred550, q.le.trans (core_arithmetic_eq_lem_13686.trans c), g⟩

end PureShimuraBounds.PolynomialRingsNs768
