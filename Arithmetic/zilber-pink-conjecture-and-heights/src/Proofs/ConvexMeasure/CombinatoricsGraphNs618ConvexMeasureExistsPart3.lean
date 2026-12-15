module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

section CombinatoricsGraphNs822
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem convex_measure_exists_lem_300 {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    convexMeasureDef_844 p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = IsConvexMeasureExistsPred82 p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold IsConvexMeasureExistsPred82
  rw [Int.cast_zero]

end CombinatoricsGraphNs822

variable {Y N' H' k : ℕ} {G : Subgroup convexMeasureDef_312} [Fintype G]

theorem convex_measure_prop_of_prime_zmod_lem_52 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_lt_hyp_1960 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (h_step_hyp_58940 : (logSqrtDef_14 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x).CoreArithmeticNs3170 P) :
    (logSqrtDef_14 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x).IsPrimeExistsPred186 P (w.A.res P)
        (w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] Ê) =
      (w.core P).convexMeasureDef_4 (((k : ℝ) * t).toNNReal⁻¹ •
        (IsConvexMeasureExistsPred76 (P : ℕ) (primeDef_26 (P : ℕ) Y H' G)
          (zmodDef_300 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (coreArithmeticDef_112 Y N') G) (IsLogSqrtInjLePred Y H' hk x)).convex_measure_eq_lem_120
          ((0 : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ)))) := by
  set D := logSqrtDef_14 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_lt_hyp_1960 hk ht hθ hθ₁ x with hD
  set x' := IsLogSqrtInjLePred Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x' j).1 with hc
  have h_ne_zero_hyp_186 : ∀ j, D.submoduleZmodDef_2 j = !![1, -(c j); 0, 1] := fun j => rfl
  have coreArithmeticDef_2740 : ∀ j, D.coreArithmeticDef_22 P j = (((c j : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    intro j
    simp [ConvexMeasureNs228.coreArithmeticDef_22, h_ne_zero_hyp_186]
  have h_mem_hyp_1784 : ∀ j, primeDef_26 (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ))) := by
    intro j
    simp [primeDef_26, linear_recurrence_le_lem, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply h_step_hyp_58940.1
    exact (coreArithmeticDef_2740 a).trans ((congrArg _ hab).trans (coreArithmeticDef_2740 b).symm)
  have hu : w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] Ê = (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n om (Ê 1)) := by
    simp only [CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, ConvexMeasureNs878.convex_measure_eq_lem_4176, CombinatoricsGraphNs232.cone_2, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have h_norm_le_hyp_48 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_step_hyp_7462 : ∀ j, (w.A.res P).F (D.val_fld_3394 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : convexMeasureDef_312) • convexMeasureDef_424 (w.A.res P) (coreArithmeticDef_112 Y N')) := by
    intro j
    show (w.A.res P).F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : convexMeasureDef_312).1) = _
    obtain ⟨I, hI⟩ := convex_measure_eq_lem_3806 (coreArithmeticDef_112 Y N')
    have hps : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (coreArithmeticDef_112 Y N')).tensorLiouvilleDef_6 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨I, hI.tensorLiouvilleDef_6 h_norm_le_hyp_48⟩
    rw [← ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ hps, ConvexMeasureNs210.scale _ _ _ hθ.ne' ⟨I, hI⟩, ConvexMeasureNs210.convex_measure_eq_lem_4068,
      ConvexMeasureNs210.convex_measure_eq_lem_14]
    rfl
  have val_fld_5684 : (fun j => t.toNNReal • ((w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.coreArithmeticDef_2316 j)) ⊞₂
      (w.A.res P).F (D.val_fld_3394 j))) = fun j => (w.core P).convexMeasureDef_4
        (zmodDef_300 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (coreArithmeticDef_112 Y N') G (x' j)) := by
    funext j
    rw [h_step_hyp_7462 j, hu]
    simp only [zmodDef_300, zmodZmodDef_212, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_eq_lem_510, Core.convex_measure_eq_lem_3386, abs_mem_lem_372,
      Core.convex_measure_iff_lem_276 (w.core P) (combinatorics_graph_eq_lem_926 _ _ _)]
    rfl
  unfold ConvexMeasureNs228.IsPrimeExistsPred186 IsConvexMeasureExistsPred76
  rw [convex_measure_eq_lem_6696, Core.convex_measure_eq_zero_lem_566]
  congr 1
  refine (convex_measure_exists_lem_300 (P : ℕ) (D.coreArithmeticDef_22 P) c coreArithmeticDef_2740 (fun j => t.toNNReal • ((w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.coreArithmeticDef_2316 j)) ⊞₂ (w.A.res P).F (D.val_fld_3394 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).convexMeasureDef_4 (convex_measure_exists_lem_300 (P : ℕ) (fun j => primeDef_26 (P : ℕ) Y H' G (x' j)) c h_mem_hyp_1784
    fun j => zmodDef_300 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (coreArithmeticDef_112 Y N') G (x' j))).symm
  rw [convex_measure_eq_of_inj_zmod_lem_4 (w.core P) c hinj]
  exact congrArg (fun z => IsConvexMeasureExistsPred82 (P : ℕ) c z 0) val_fld_5684

end AnalyticZeroFree
