import Proofs.CoreArithmetic.YCoreArithmeticEq
import Proofs.MatrixLinear.YMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1548.Y
open MvPolynomial IntermediateField Set GT UniformBounds Module NumberField Arithmetic2.HeightTransfer
theorem polynomial_rings_prop_of_discr_finrank_lem (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (sub : IsMatrixLinearEqPred912) (V : PolynomialRingsNs2042.IsAbsExistsPred164) {G : ℕ → ℕ} (mono : Monotone G) (Lv : Arithmetic2.ProjectiveHeights.LevelWith G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (MatrixLinearNs1858 : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, MatrixLinearNs360.EffectiveForm.AlgOfSize g (x ∘ T) (x b)) (gt : GeneralType ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (core_arithmetic_eq_lem_10620 : (discr F).natAbs ≤ g) (sp : ArtinGaloisNs3042.polyIdealPrimeDef ℚ x ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℚ y) :
    MatrixLinearNs360.EffectiveForm.Exceptional (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have zmod_le_lem_104 : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (zmod_le_lem_104.trans MatrixLinearNs1858) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, polynomial_rings_iff_lem_218, f, r, ind⟩ := complex_analytic_exists_of_mvpoly_poly_lem matrixLinearDef_1116 sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := polynomial_rings_prop_lem_560 polynomial_rings_iff_lem_218
  let X : ConvexMeasureIncNs M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact polynomial_rings_iff_lem_218.dual i j }
  have size : X.PolynomialRingsNs10 (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact mvpoly_poly_eq_lem_670 (combinatorics_graph_le_lem_2588 (x ∘ T)) (by omega)
    · exact mvpoly_poly_eq_lem_670 (sz b) (by omega)
  have sec : ∀ i, X.AbelianHeightsNs520 (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b val_iff_lem_160 _ _ => by
    obtain ⟨-, mvpoly_poly_eq_lem_1152, w, -, h⟩ := val_iff_lem_160
    obtain ⟨u, p, q, c⟩ := val_ne_zero_lem_84 (r i).2 (r i).1 m0 (matrix_linear_prop_of_mvpoly_poly_lem_192 val_abs_ne_zero_lem_4 gt.1 (r := n - 1) w tb (by omega) mvpoly_poly_eq_lem_1152 h)
    have e : X.combinatorics_graph_le_lem_16 u = ArtinGaloisNs3042.IsInfPlaceFinPlaceExistsPred4 D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : count_2 (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold Arithmetic2.HeightTransfer.count_2
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine abelianHeightsDef_16 fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, matrix_lt_lem_32 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (polynomial_rings_eq_of_mvpoly_poly_lem_1040 y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 x P).trans e))))).imp (fun h => ?_) fun h i => witt_subspace_le_of_fin_place_lem_126 core_arithmetic_eq_lem_10620 ((val_iff_lem_104 y i).trans (h.trans ?_))
  · exact mvpoly_poly_eq_lem_670 (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem polynomial_rings_exists_lem_736 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (sub : UniformBounds.IsMatrixLinearEqPred912) : UniformPoints2.Y.IsCoreArithmeticEqPred1014 := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ MatrixLinearNs1858 _ x T top tb sz gt F _ _ y dg core_arithmetic_eq_lem_10620 sp =>
    polynomial_rings_prop_of_discr_finrank_lem matrixLinearDef_1116 val_abs_ne_zero_lem_4 sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl MatrixLinearNs1858 x T top tb sz gt F y dg core_arithmetic_eq_lem_10620 sp⟩
end UniformPoints2.PolynomialRingsNs1548.Y
