import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs722

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1090 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space2 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem mvpoly_poly_lt_lem_20 (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem polynomial_rings_prop_of_mvpoly_poly_lem_612 (h_step_hyp_54146 : SchemesCurvesStruct152) (h_step_hyp_40010 : SchemesCurvesNs618)
    (h_step_hyp_47220 : SchemesCurvesStruct32) (h_step_hyp_41150 : Birational) (h_eq_hyp_6090 : MvpolyPolyStruct270)
    (k : Type) [Field k] [Algebra k ℂ] (V : PolynomialRingsNs1224 k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (matrix_linear_mem_lem_1702 : HasTrdeg k V.SchemesCurvesStruct8 n)
    (hG : G.IsHomogeneous g) (h_mem_hyp_686 : G ∉ V.ideal)
    (h_step_hyp_26900 : ∀ (Y : ArtinGaloisNs80 k V.SchemesCurvesStruct8) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      IsClosedNeZeroPred {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.matrix_linear_nonempty_lem_12, (fun i => aeval y (a i)) ∈ insert 0 {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.matrix_linear_nonempty_lem_12, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.IsDerivLePred x D) :
    IsSchemesCurvesExistsPred108 k V.SchemesCurvesStruct8 n := by
  have := mvpoly_poly_lt_lem_20 k
  obtain ⟨Y₀⟩ := h_step_hyp_54146 k V
  obtain ⟨Y, hY⟩ := h_step_hyp_40010 k V.SchemesCurvesStruct8 ⟨Y₀⟩
  obtain ⟨C, hC⟩ := h_step_hyp_47220 k V.SchemesCurvesStruct8 n Y matrix_linear_mem_lem_1702 hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, coeff_ne_zero_of_val_lem, h_mem_hyp_2430⟩ := h_step_hyp_41150 k V Y C.matrix_linear_nonempty_lem_12 G g hC hG h_mem_hyp_686
  refine h_eq_hyp_6090 k V.SchemesCurvesStruct8 n Y C (h * aeval a G) hn matrix_linear_mem_lem_1702 hC coeff_ne_zero_of_val_lem ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have h_tendsto_hyp_40 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact h_step_hyp_26900 Y C e e' a b h hclosed he hb ha h_mem_hyp_2430 y hy hh h_tendsto_hyp_40

end PolynomialRingsNs722

open PolynomialRingsNs722 in
theorem ideal_prime_abs_eq_lem : IsCoreArithmeticEqPred1122 := by
  intro h_step_hyp_54146 h_step_hyp_40010 h_step_hyp_47220 h_step_hyp_41150 h_step_hyp_26900 h_eq_hyp_6090 k _ _ V n hn matrix_linear_mem_lem_1702 h_step_hyp_12358
  refine polynomial_rings_prop_of_mvpoly_poly_lem_612 h_step_hyp_54146 h_step_hyp_40010 h_step_hyp_47220 h_step_hyp_41150 h_eq_hyp_6090 k V n 0 1 hn matrix_linear_mem_lem_1702
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ h_mem_hyp_2430 y hy hh _
  refine h_step_hyp_26900 (Y.M + 1) n (V.M + 1) e C {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed h_step_hyp_12358 he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
    exact h_mem_hyp_2430 z hz
  · rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1090]

open PolynomialRingsNs722 in
theorem artin_galois_eq_lem_142 : IsCoreArithmeticEqPred270 := by
  intro h_step_hyp_54146 h_step_hyp_40010 h_step_hyp_47220 h_step_hyp_41150 h_step_hyp_26900 h_eq_hyp_6090 k _ _ V n e G hn matrix_linear_mem_lem_1702 hG h_mem_hyp_686 hMod
  refine polynomial_rings_prop_of_mvpoly_poly_lem_612 h_step_hyp_54146 h_step_hyp_40010 h_step_hyp_47220 h_step_hyp_41150 h_eq_hyp_6090 k V n e G hn matrix_linear_mem_lem_1702 hG h_mem_hyp_686 ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha h_mem_hyp_2430 y hy hh h_tendsto_hyp_40
  refine h_step_hyp_26900 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : Space2 (V.M + 1) | V.IsWittSubspacePropPred52 y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
    exact h_mem_hyp_2430 z hz
  · rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
  · simpa only [polynomial_rings_eq_of_mvpoly_poly_lem_1090, Set.mem_ofPred_eq] using h_tendsto_hyp_40

end Arithmetic2.Hyperbolic
