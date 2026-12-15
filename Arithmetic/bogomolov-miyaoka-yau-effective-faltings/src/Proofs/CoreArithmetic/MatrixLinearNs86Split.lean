import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem CoreArithmeticNs1078.split (la : IsMatrixLinearExistsPred214) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (X : Frame k F) (n : ℤ) (f q : F) : sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q + sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q =
      sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X 1) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X (X.x * f)) q) - sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X (X.x * f)) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X 1) q) +
        (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X X.x) q) - sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X X.x) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [sum_eq_lem_6, X.hD]
  ring

theorem core_arithmetic_eq_lem_8794 : IsMatrixLinearEqPred1242 := by
  intro cl co la abs_ne_zero_lem_124 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.val_fld_5046
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place k F → F, (∀ P : Place k F, P.nat_deg_exists_lem (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.polynomial_rings_exists_lem_18 := by
    refine ⟨fun P => if P ∈ D then z P else P.polynomial_rings_exists_lem_18, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  let α : F → Place k F → ℤ → k := fun g P i => P.mvpoly_poly_tot_deg_exists_lem (z' P) i (g * X.D (z' P))
  refine ⟨(IsAbsPropPred42 (α 1) (α (X.x * f)) + IsAbsPropPred42 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT IsMatrixSumEqPred2 using hT
  have := abs_ne_zero_lem_124 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, artin_galois_iff_lem_136 cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 X.x) (IsMatrixSumEqPred2 (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using CoreArithmeticNs1078.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (artin_galois_iff_lem_136 cl).1 (he x hx j).1 P) _
        (by rw [matrix_linear_eq_lem_8260]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
