module

public import Proofs.ConvexMeasure.ConvexMeasureNs212SumLePred24
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def up {κ m k : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) (β : MatrixLinearNs1586 κ k) : MatrixLinearNs1586 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ artin_galois_eq_lem_8704)⟩)

section Helpers

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def ideal_prime_eq_zero_lem (α : MatrixLinearNs1586 κ m) (h : (α.2 : ℕ) ≤ k) : MatrixLinearNs1586 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem inj_eq_lem_320 (artin_galois_eq_lem_8704 : k ≤ m) : Function.Injective (up (κ := κ) artin_galois_eq_lem_8704) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def IsConvexMeasureLePred38 (artin_galois_eq_lem_8704 : k ≤ m) : {α : MatrixLinearNs1586 κ m // (α.2 : ℕ) ≤ k} ≃ MatrixLinearNs1586 κ k where
  toFun a := ideal_prime_eq_zero_lem a.1 a.2
  invFun β := ⟨up artin_galois_eq_lem_8704 β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem artin_galois_eq_of_inj_lem_6 (artin_galois_eq_lem_8704 : k ≤ m) {R : towerBound → (MatrixLinearNs1586 κ m → ZMod q')} (hR : MatrixLinearNs1134 R) :
    MatrixLinearNs1134 fun o β => R o (up artin_galois_eq_lem_8704 β) := by
  have h := convex_measure_eq_lem_4042 hR ((Equiv.piEquivPiSubtypeProd (fun α : MatrixLinearNs1586 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (IsConvexMeasureLePred38 artin_galois_eq_lem_8704) (Equiv.refl _)) (Equiv.refl _)))
  exact convex_measure_eq_lem_6298 (E' := fun o (a : {α : MatrixLinearNs1586 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def zmodZmodDef_98 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem zmod_eq_lem_634 (n m : ℕ) [NeZero n] [NeZero m] : CoreArithmeticNs118 (zmodZmodDef_98 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zmodZmodDef_98 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zmodZmodDef_98]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zmodZmodDef_98] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def zmodZmodDef_262 (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem convex_measure_eq_lem_2294 {Γ : Type} (Z : towerBound → Γ) (c : ℝ≥0) (z : w.A.M.F) : absDef_484 Z (c • z) = c • absDef_484 Z z := by
  have hp := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 z
  have hp1 : ConvexMeasureConeNs2 Z (absDef_484 Z z) := hp.1
  have hp2 : tensorLiouvilleDef_126 z (absDef_484 Z z) = norm_integral_eq_of_measurable_lem (absDef_484 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (absDef_484 Z z) u := fun u hu => hp.2.2.1 u hu
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 ((closed_abs_eq_lem_2 Z).1.smul c _ hp1)
    (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp3 v core_arithmetic_eq_lem_15176) (NNReal.coe_nonneg c)
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476, hp2]
    exact le_of_eq (by ring)

private theorem convex_measure_eq_lem_6502 {Γ Δ : Type} {L : towerBound → Γ} {L' : towerBound → Δ} (h_mem_hyp_3192 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hxL : ConvexMeasureConeNs2 L x) (hy : ConvexMeasureConeNs2 L' y) (hy' : ConvexMeasureConeNs2 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : ConvexMeasureConeNs14 (0 : w.A.M.F) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_zero_lem_854])
  have h_step_hyp_33704 : ConvexMeasureConeNs14 (x ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3976 hx
  have h := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h_mem_hyp_3192 (convex_measure_eq_lem_3976 hx) i0 h_step_hyp_33704 hxL (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 L) hy hy').2.2
  simpa only [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] using h

private def zmodZmodDef_240 (lam c' : ℝ≥0) (F : MatrixLinearNs1586 κ m → ConvexMeasureNs1988 w (ZMod Q)) (G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q'))
    (α : MatrixLinearNs1586 κ m) : ConvexMeasureNs1988 w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    PolynomialRingsNs52.add (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodZmodDef_98 Q q') (zmod_eq_lem_634 Q q') (F α))
      (PolynomialRingsNs52.add (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.coreArithmeticDef_2316 lam))
        (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.smul c' (G (ideal_prime_eq_zero_lem α h)))))
  else PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.fst PolynomialRingsNs52.matrix_linear_eq_lem_9628 (F α)

private theorem convex_measure_prop_of_zmod_lem_150 (artin_galois_eq_lem_8704 : k ≤ m) (lam c' : ℝ≥0) {F H : MatrixLinearNs1586 κ m → ConvexMeasureNs1988 w (ZMod Q)}
    {G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q')} {e : MatrixLinearNs1586 κ m → ℝ}
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (β : MatrixLinearNs1586 κ k) (Z : towerBound → ZMod Q) (X' : towerBound → ZMod q'), MatrixLinearNs1134 (fun o => (Z o, X' o)) →
      dist (absDef_484 Z (((F (up artin_galois_eq_lem_8704 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) ((H (up artin_galois_eq_lem_8704 β)).Y Z) ≤ e (up artin_galois_eq_lem_8704 β))
    (h_step_hyp_34514 : ∀ α : MatrixLinearNs1586 κ m, k < (α.2 : ℕ) → PolynomialRingsNs52.MatrixLinearExpansionNs (F α) (H α) (e α)) (α : MatrixLinearNs1586 κ m) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.push (zmodZmodDef_240 lam c' F G α)) (H α) (e α) := by
  intro Z IsConvexMeasureExistsPred82
  obtain ⟨X', hX', h_step_hyp_26658⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q') IsConvexMeasureExistsPred82.1
  have h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') := convex_measure_iff_lem_102.2 ⟨IsConvexMeasureExistsPred82, hX', h_step_hyp_26658.symm⟩
  rw [PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ Z X' h_eq_hyp_4346]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => Z o - ((X' o).val : ZMod Q)) X') := convex_measure_eq_lem_4042 h_eq_hyp_4346 (zmodZmodDef_262 Q q')
    obtain ⟨h_step_hyp_10218, -, h_eq_hyp_4546⟩ := convex_measure_iff_lem_102.1 hL
    have zmodDef_48 : (zmodZmodDef_240 lam c' F G α).Y (mvpoly_poly_eq_lem_28 Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (ideal_prime_eq_zero_lem α h)).Y X') ⊞₂
          lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' := by
      unfold zmodZmodDef_240
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ c' • (G (ideal_prime_eq_zero_lem α h)).Y X') = _
      rw [convex_measure_eq_lem_5090 (lam • _) (c' • _)]
      exact (convex_measure_eq_lem_6502 h_eq_hyp_4546 ((F α).mean _ h_step_hyp_10218) ((F α).fix _ h_step_hyp_10218)
        ((ConvexMeasureNs1988.smul c' (G (ideal_prime_eq_zero_lem α h))).fix X' hX') ((ConvexMeasureNs1988.coreArithmeticDef_2316 lam).fix X' hX')).symm
    rw [zmodDef_48]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152 (ideal_prime_eq_zero_lem α h) Z X' h_eq_hyp_4346
  · have zmodDef_48 : (zmodZmodDef_240 lam c' F G α).Y (mvpoly_poly_eq_lem_28 Z X') = (F α).Y Z := by
      unfold zmodZmodDef_240
      rw [dif_neg h]
      rfl
    rw [zmodDef_48, ConvexMeasureNs1308.convex_measure_eq_lem_4636 ((F α).fix Z IsConvexMeasureExistsPred82)]
    exact h_step_hyp_34514 α (by omega) Z IsConvexMeasureExistsPred82

private def zmodDef_104 (artin_galois_eq_lem_8704 : k ≤ m) (F : MatrixLinearNs1586 κ m → ConvexMeasureNs1988 w (ZMod Q)) (X : towerBound → MatrixLinearNs1586 κ m → ZMod Q)
    (R : towerBound → MatrixLinearNs1586 κ m → ZMod q') (α : MatrixLinearNs1586 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def zmodDef_190 (artin_galois_eq_lem_8704 : k ≤ m) (lam c' : ℝ≥0) (G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q')) (R : towerBound → MatrixLinearNs1586 κ m → ZMod q')
    (β : MatrixLinearNs1586 κ k) : w.A.M.F :=
  lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => R o (up artin_galois_eq_lem_8704 β)) ⊞₂ c' • (G β).Y fun o => R o (up artin_galois_eq_lem_8704 β)

private def zmodDef_78 (artin_galois_eq_lem_8704 : k ≤ m) (lam c' : ℝ≥0) (G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q')) (R : towerBound → MatrixLinearNs1586 κ m → ZMod q')
    (α : MatrixLinearNs1586 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then zmodDef_190 artin_galois_eq_lem_8704 lam c' G R (ideal_prime_eq_zero_lem α h) else 0

private theorem IsMvpolyPolyEqPred34 (artin_galois_eq_lem_8704 : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : MatrixLinearNs1586 κ m → ConvexMeasureNs1988 w (ZMod Q)) (G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q'))
    (X : towerBound → MatrixLinearNs1586 κ m → ZMod Q) (R : towerBound → MatrixLinearNs1586 κ m → ZMod q') (hV : MatrixLinearNs1134 fun o α => (X o α, R o α))
    (hU : MatrixLinearNs1134 fun o β => R o (up artin_galois_eq_lem_8704 β)) :
    (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_276 (κ := κ) (m := m) (k := k) Q q') (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
      (zmodZmodDef_256 (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 a) (ConvexMeasureNs1988.smul b (ConvexMeasureNs1988.coreArithmeticDef_34 G))))).Y
        (mvpoly_poly_eq_lem_28 X fun o β => R o (up artin_galois_eq_lem_8704 β)) =
      c • (ConvexMeasureNs1988.coreArithmeticDef_34 (zmodZmodDef_240 lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨h_le_hyp_6386, h_witt_ne_hyp⟩ := (convex_measure_iff_lem_316 (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨h_eq_hyp_734, h_step_hyp_61630⟩ := (convex_measure_iff_lem_316 (E := fun β o => R o (up artin_galois_eq_lem_8704 β))).1 hU
  have hC := fun α : MatrixLinearNs1586 κ m => core_arithmetic_mem_lem_642 w.A (fun o => (X o α, R o α))
  have h_step_hyp_18228 : ∀ α, MatrixLinearNs1134 fun o => R o α := fun α => convex_measure_eq_lem_7358 (h_le_hyp_6386 α)
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => convex_measure_eq_lem_6298 (h_le_hyp_6386 α)
  have h_eq_hyp_2418 : ∀ α o, ((((IsConvexMeasureLePred46 (m := m) k fun β => (((R o (up artin_galois_eq_lem_8704 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold IsConvexMeasureLePred46
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((IsConvexMeasureLePred46 (m := m) k fun β => (((R o (up artin_galois_eq_lem_8704 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = zmodDef_104 artin_galois_eq_lem_8704 F X R := by
    funext α
    unfold zmodDef_104
    split_ifs with h
    · congr 1; funext o; rw [h_eq_hyp_2418, if_pos h]
    · congr 1; funext o; rw [h_eq_hyp_2418, if_neg h, sub_zero]
  have h_mem_hyp_3670 : ∀ α, zmodDef_104 artin_galois_eq_lem_8704 F X R α ∈ absDef_476 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold zmodDef_104
    split_ifs with h
    · have hS : MatrixLinearNs1134 fun o => zmodZmodDef_98 Q q' (X o α, R o α) :=
        PolynomialRingsNs52.convex_measure_eq_lem_5558 (zmod_eq_lem_634 Q q') _ (h_le_hyp_6386 α)
      exact ⟨ConvexMeasureConeNs2.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (zmodZmodDef_98 Q q') h), (F α).mean _ hS⟩
    · exact ⟨ConvexMeasureConeNs2.mono ((F α).fix _ (h_det_hyp_82 α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (h_det_hyp_82 α)⟩
  have h_mem_hyp_938 : ∀ α, zmodDef_78 artin_galois_eq_lem_8704 lam c' G R α ∈ absDef_476 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold zmodDef_78
    split_ifs with h
    · have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => R o α) ∈ absDef_476 w.A (fun o => (X o α, R o α)) :=
        ⟨ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_18228 α).1) (fun ω ω' h => congrArg Prod.snd h), PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_step_hyp_18228 α).1⟩
      have hG : (G (ideal_prime_eq_zero_lem α h)).Y (fun o => R o α) ∈ absDef_476 w.A (fun o => (X o α, R o α)) :=
        ⟨ConvexMeasureConeNs2.mono ((G _).fix _ (h_step_hyp_18228 α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (h_step_hyp_18228 α)⟩
      exact (hC α).box _ ((hC α).smul lam _ h_step_hyp_45158) _ ((hC α).smul c' _ hG)
    · exact ⟨PolynomialRingsNs52.convex_measure_eq_lem_4236 _, PolynomialRingsNs52.convex_measure_eq_zero_lem_180⟩
  have h1 : core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_190 artin_galois_eq_lem_8704 lam c' G R) = core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_78 artin_galois_eq_lem_8704 lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_witt_ne_hyp (x := zmodDef_78 artin_galois_eq_lem_8704 lam c' G R)
      fun α => ⟨convex_measure_eq_lem_3976 (h_mem_hyp_938 α).2, (h_mem_hyp_938 α).1⟩
    have e1 := convex_measure_mem_lem_464 hK (zmodDef_78 artin_galois_eq_lem_8704 lam c' G R) hmem (up artin_galois_eq_lem_8704) Finset.univ
      fun i _ j _ hij => inj_eq_lem_320 artin_galois_eq_lem_8704 hij
    have e2 := card_eq_zero_lem_10 hK (zmodDef_78 artin_galois_eq_lem_8704 lam c' G R) hmem _ Finset.univ (Finset.univ.image (up artin_galois_eq_lem_8704)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold zmodDef_78
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨ideal_prime_eq_zero_lem α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold zmodDef_78
    rw [dif_pos (show ((up artin_galois_eq_lem_8704 β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o β => R o (up artin_galois_eq_lem_8704 β)) ⊞₂
      c' • core_arithmetic_prop_lem_1546 Finset.univ (fun β => (G β).Y fun o => R o (up artin_galois_eq_lem_8704 β)) = core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_190 artin_galois_eq_lem_8704 lam c' G R) := by
    have h_step_hyp_61286 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o β => R o (up artin_galois_eq_lem_8704 β)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun β => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => R o (up artin_galois_eq_lem_8704 β) :=
      (artin_galois_eq_lem_10080 w.A h_step_hyp_61630 fun β => (h_eq_hyp_734 β).1).symm
    rw [h_step_hyp_61286, MatrixLinearNs370.convex_measure_eq_lem_336, MatrixLinearNs370.convex_measure_eq_lem_336]
    exact (sum_eq_lem_1954 w.A h_step_hyp_61630
      (fun β => (core_arithmetic_mem_lem_642 w.A _).smul lam _ ⟨convex_measure_eq_lem_6708 (h_eq_hyp_734 β).1, PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_eq_hyp_734 β).1⟩)
      (fun β => (core_arithmetic_mem_lem_642 w.A _).smul c' _ ⟨(G β).fix _ (h_eq_hyp_734 β), (G β).mean _ (h_eq_hyp_734 β)⟩)).2
  have h3 := (sum_eq_lem_1954 w.A h_witt_ne_hyp h_mem_hyp_3670 h_mem_hyp_938).2
  have h4 : (fun α => zmodDef_104 artin_galois_eq_lem_8704 F X R α ⊞₂ zmodDef_78 artin_galois_eq_lem_8704 lam c' G R α) =
      fun α => (zmodZmodDef_240 lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold zmodDef_104 zmodDef_78 zmodZmodDef_240
    split_ifs with h
    · rfl
    · rw [convex_measure_eq_lem_2852]; rfl
  show c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((IsConvexMeasureLePred46 (m := m) k fun β => (((R o (up artin_galois_eq_lem_8704 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o β => R o (up artin_galois_eq_lem_8704 β)) ⊞₂
        b • core_arithmetic_prop_lem_1546 Finset.univ (fun β => (G β).Y fun o => R o (up artin_galois_eq_lem_8704 β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, h2, h1, h3, h4]
  rfl

end Helpers

theorem convex_measure_prop_of_zmod_lem_204 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (artin_galois_eq_lem_8704 : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : MatrixLinearNs1586 κ m → ConvexMeasureNs1988 w (ZMod Q)} {G : MatrixLinearNs1586 κ k → ConvexMeasureNs1988 w (ZMod q')} {e : MatrixLinearNs1586 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (β : MatrixLinearNs1586 κ k) (Z : towerBound → ZMod Q) (X' : towerBound → ZMod q'), MatrixLinearNs1134 (fun o => (Z o, X' o)) →
      dist (absDef_484 Z (((F (up artin_galois_eq_lem_8704 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) ((H (up artin_galois_eq_lem_8704 β)).Y Z) ≤ e (up artin_galois_eq_lem_8704 β))
    (h_step_hyp_34514 : ∀ α : MatrixLinearNs1586 κ m, k < (α.2 : ℕ) → PolynomialRingsNs52.MatrixLinearExpansionNs (F α) (H α) (e α)) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (zmodZmodDef_92 (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 a) (ConvexMeasureNs1988.smul b (ConvexMeasureNs1988.coreArithmeticDef_34 G))))
      (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := PolynomialRingsNs52.MatrixLinearExpansionNs.smul c (PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 fun α => convex_measure_prop_of_zmod_lem_150 (F := F) (H := H) (G := G) artin_galois_eq_lem_8704 lam c' polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514 α)
  intro X hX
  obtain ⟨R, hR, h_step_hyp_26658⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs1586 κ m → ZMod q') hX.1
  have hXR : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X R) := convex_measure_iff_lem_102.2 ⟨hX, hR, h_step_hyp_26658.symm⟩
  have hV : MatrixLinearNs1134 fun o α => (X o α, R o α) := convex_measure_eq_lem_4042 hXR PolynomialRingsNs52.IsConvexMeasureEqPred198
  have hU := artin_galois_eq_of_inj_lem_6 artin_galois_eq_lem_8704 hR
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o β => R o (up artin_galois_eq_lem_8704 β)) :=
    convex_measure_iff_lem_102.2 ⟨hX, hU, Indep.mono h_step_hyp_26658.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have zmodDef_48 : (zmodZmodDef_92 (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 a) (ConvexMeasureNs1988.smul b (ConvexMeasureNs1988.coreArithmeticDef_34 G)))).Y X =
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => PolynomialRingsNs52.push (zmodZmodDef_240 lam c' F G α)).smul c).Y X := by
    show (PolynomialRingsNs52.push _).Y X = c • (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => PolynomialRingsNs52.push (zmodZmodDef_240 lam c' F G α)).Y X
    rw [PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ X _ h_le_hyp_10292, IsMvpolyPolyEqPred34 artin_galois_eq_lem_8704 c a b lam c' ha hb F G X R hV hU, convex_measure_eq_lem_2294,
      ← PolynomialRingsNs52.convex_measure_eq_lem_2932 (zmodZmodDef_240 lam c' F G) X hX, PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ X R hXR]
    rfl
  rw [zmodDef_48]
  exact hN X hX

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946
