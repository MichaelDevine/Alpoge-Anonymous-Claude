module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleScalarConvexMeasureMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart33

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N}

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f)
variable (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f) {x : ConvexMeasureNs406 N}

include hQ in
private theorem matrix_mem_lem_52 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem exp_mem_lem_10 (hx : Q x) (β t : ℝ) : R.expDef_6 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.matrix_mem_lem_52 hQ) (R.T.submodule_lt_lem_10 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem exp_eq_lem_8 (hx : Q x) (β : ℝ) : Antitone (R.expDef_6 x β) := fun t _ h =>
  le_inf inf_le_left (R.convex_measure_le_lem_2754 hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem convex_measure_mem_lem_212 (hx : Q x) (β : ℝ) : R.T.CoreArithmeticNs2624 (Set.range (R.expDef_6 x β)) (R.convex_measure_eq_lem_4730 x β) :=
  (Closed2.tendsto_eq_lem_182 (R.exp_mem_lem_10 hQ hx β) (R.exp_eq_lem_8 hQ hf hp hx β)).1
private theorem convex_measure_le_lem_572 (hx : Q x) (β : ℝ) : R.convex_measure_eq_lem_4730 x β ∈ R.T.C Unit := (R.convex_measure_mem_lem_212 hQ hf hp hx β).1
private theorem convex_measure_le_lem_3368 (hx : Q x) (β t : ℝ) : R.convex_measure_eq_lem_4730 x β ≤ R.expDef_6 x β t := (R.convex_measure_mem_lem_212 hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem convex_measure_eq_lem_3776 (hx : Q x) (β φ : ℝ) :
    R.T.toCoreArithmeticNs3730.MatrixLinearExpansionNs atTop (R.expDef_6 x β) fun _ => R.T.coreArithmeticDef_804 φ (R.convex_measure_eq_lem_4730 x β) :=
  (Closed2.tendsto_eq_lem_182 (R.exp_mem_lem_10 hQ hx β) (R.exp_eq_lem_8 hQ hf hp hx β)).2 φ
private theorem convex_measure_eq_lem_3648 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.coeffAbsSumDef (R.convex_measure_eq_lem_4730 x β) φ = φ * IsAbsLePred54 x.norm β := by
  refine tendsto_nhds_unique
    (Closed2.tendsto_eq_lem_460 (R.convex_measure_le_lem_572 hQ hf hp hx β) (R.convex_measure_le_lem_3368 hQ hf hp hx β) (R.convex_measure_eq_lem_3776 hQ hf hp hx β φ))
    (((tendsto_eq_lem_584 x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [expDef_6, R.convex_measure_eq_lem_6990 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).combinatorics_graph_eq_lem_6066 (Real.exp_pos t),
    Function.comp_apply]
theorem convex_measure_eq_lem_5324 (hx : Q x) (β : ℝ) :
    R.T.ConvexMeasureNs26 (R.convex_measure_eq_lem_4730 x β) ∧ R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 x β) = IsAbsLePred54 x.norm β := by
  have rk : R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 x β) = IsAbsLePred54 x.norm β := (R.convex_measure_eq_lem_3648 hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.convex_measure_eq_lem_4730 x β ≤ R.T.o.pow Unit := (R.convex_measure_le_lem_3368 hQ hf hp hx β 0).trans (inf_le_left.trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).ge)
  exact ⟨(Closed2.convex_measure_iff_lem_190 (R.convex_measure_le_lem_572 hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.convex_measure_eq_lem_3648 hQ hf hp hx β hφ, rk⟩
theorem exp_lt_lem_10 (hx : Q x) : Antitone (R.convex_measure_eq_lem_4730 x) := fun β β' h => by
  refine (R.convex_measure_mem_lem_212 hQ hf hp hx β).2.2 _ (R.convex_measure_le_lem_572 hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.convex_measure_le_lem_3368 hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed2.convex_measure_le_lem_3892
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem log_eq_lem_204 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.convex_measure_eq_lem_4730 (x.tensorLiouvilleDef_6 ξ) (ξ * β) = R.convex_measure_eq_lem_4730 x β := by
  have e : R.expDef_6 (x.tensorLiouvilleDef_6 ξ) (ξ * β) = R.expDef_6 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [expDef_6, Function.comp_apply, Real.exp_add, Real.exp_log hξ, ConvexMeasureNs406.core_arithmetic_eq_lem_11424, mul_assoc]
  rw [convex_measure_eq_lem_4730, convex_measure_eq_lem_4730, e, (add_right_surjective _).range_comp]
theorem convex_measure_le_lem_3222 (β : ℝ) : R.convex_measure_eq_lem_4730 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.convex_measure_eq_lem_5324 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).inf_place_abs_iff_lem.2 rfl, integrable_le_lem_8] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.abs_le_lem_12 Closed2.card_eq_zero_lem_52.1 pure.2.1 ?_).trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _)
    rw [Closed2.card_eq_zero_lem_52.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (Closed2.convex_measure_eq_zero_lem_876.1.abs_le_lem_12 pure bot_le (rk.trans Closed2.convex_measure_eq_zero_lem_876.2.symm).le).symm
theorem convex_measure_eq_lem_6252 (hx : Q x) : R.T.ConvexMeasureNs488 (Set.range fun β => R.T.tensorPower (-β) (R.convex_measure_eq_lem_4730 x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.convex_measure_eq_lem_5324 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, convex_measure_eq_lem_7024⟩ := Closed2.card_integral_exists_of_integrable_lem (fun β => (R.convex_measure_eq_lem_5324 hQ hf hp hx β).1)
    (R.exp_lt_lem_10 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_integral_eq_zero_lem _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_eq_zero_lem_32] at convex_measure_eq_lem_7024
  obtain ⟨-, -, h_step_hyp_9654⟩ := R.convex_measure_eq_zero_lem_1046 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.convex_measure_eq_lem_4730 x β ≤ R.T.tensorPower β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, ConvexMeasureNs406.convex_measure_eq_lem_7410] using (R.convex_measure_le_lem_3368 hQ hf hp hx β 0).trans inf_le_right
    have := (Closed2.submodule_abs_le_lem_32 (-β) (R.convex_measure_le_lem_572 hQ hf hp hx β) (R.T.submodule_lt_lem_10 _ _ hC)).2 h
    rwa [← Closed2.core_arithmetic_eq_lem_15122 _ _ hC, neg_add_cancel, Closed2.convex_measure_mem_lem_46 hC] at this
  exact Closed2.matrix_linear_eq_lem_7400 hn (R.convex_measure_mem_lem_134 hx) le (h_step_hyp_9654.trans convex_measure_eq_lem_7024.symm).le ▸ sup
theorem convex_measure_eq_lem_4014 (a : R.T.ConvexMeasureNs1594 (SchemesCurvesNs400 N)) (ha : ∀ (g : SchemesCurvesNs400 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : SchemesCurvesNs400 N) (hx : Q x) (β : ℝ) : a.app g (R.convex_measure_eq_lem_4730 x β) = R.convex_measure_eq_lem_4730 (x.move g.1) β := by
  have e : ∀ t, a.app g (R.expDef_6 x β t) = R.expDef_6 (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at ho
    rw [expDef_6, a.convex_measure_prop_lem_8 g (R.matrix_mem_lem_52 hQ) (R.T.submodule_lt_lem_10 _ _ (R.mem _ hs)), ho, a.tensorPower g _ _ (R.mem _ hs), ha g _ hs,
      ConvexMeasureNs406.convex_measure_eq_lem_5404, expDef_6]
  have := a.convex_measure_prop_lem_64 g (Set.forall_mem_range.2 (R.exp_mem_lem_10 hQ hx β)) (R.convex_measure_mem_lem_212 hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.expDef_6 x β = _ from funext e] at this
  exact this.convex_measure_mem_lem_14 (R.convex_measure_mem_lem_212 hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_eq_of_matrix_lem_14 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → ConvexMeasureNs406 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.expDef_6 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (y i) (b i)) φ)) :=
  Closed2.tendsto_eq_lem_460 (Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => R.convex_measure_le_lem_572 hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => CoreArithmeticNs170.Sub.abs_le_lem_1920 _ (R.convex_measure_le_lem_3368 hQ hf hp (hy i) _ t))
    (Closed2.core_arithmetic_eq_of_matrix_lem_522 v fun i => R.convex_measure_eq_lem_3776 hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem convex_measure_prop_of_matrix_lem {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → IsMatrixMatrixExistsPred18 v → f ⟨v, fun i => (x' (a i)).tensorLiouvilleDef_6 (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).tensorLiouvilleDef_6 (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_eq_of_matrix_lem_14 hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_eq_of_matrix_lem_14 hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : inf_place_fld_8 → ConvexMeasureNs406 N) (p : inf_place_fld_8 × Set.Ioi (0 : ℝ)) : ConvexMeasureNs406 N := (x p.1).tensorLiouvilleDef_6 p.2
  let U (p : (inf_place_fld_8 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.tensorPower p.2 (R.U (y x p.1))
  let U' (p : (inf_place_fld_8 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.tensorPower (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : inf_place_fld_8 × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ y x' p₀ = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by simp only [y, p₀, ConvexMeasureNs406.convex_measure_eq_lem_7410, h₀, h₀', and_self]
  have ho := R.matrix_mem_lem_52 hQ
  obtain ⟨B, hB⟩ := CoreArithmeticNs3316.fin_place_eq_of_prime_spectrum_lem.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := CoreArithmeticNs3316.core_arithmetic_eq_of_matrix_lem_494.{0} v (fun i => (CoreArithmeticNs3316.gen (p₀, 0)).IsMatrixIffPred12 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 R.T.toConvexMeasureNs1682 R.T.toConvexMeasureNs1682 U U' (fun p => Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hy _)))
    (fun p => Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hy' _))) ⟨c, hc.le⟩
    (fun v α core_arithmetic_eq_lem_15176 => R.convex_measure_prop_of_matrix_lem_40 hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β core_arithmetic_eq_lem_15176 => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) core_arithmetic_eq_lem_15176) hc v core_arithmetic_eq_lem_15176
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, CoreArithmeticNs3316.eval, CoreArithmeticNs3730.matrix_linear_eq_lem_12718, U, U', z.1, z.2, R.U_zero, mul_zero, Closed2.convex_measure_mem_lem_46 ho,
    CoreArithmeticNs170.Sub.matrix_eq_lem_2506, ← Closed2.convex_measure_eq_lem_7308 _ ho, mul_left_comm c] at key
  simp only [Closed2.coeffAbsSumDef, expDef_6]
  rw [key, ENNReal.toReal_mul]
  rfl
end ConvexMeasureNs1674

end PlacedTensorLiouville
