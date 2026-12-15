module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleScalarConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart4
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart29
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart77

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

include hQ hf hp
private theorem matrix_mem_lem_52 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem exp_mem_lem_10 (hx : Q x) (β t : ℝ) : R.expDef_6 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.matrix_mem_lem_52 hQ hf hp) (R.T.submodule_lt_lem_10 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem exp_eq_lem_8 (hx : Q x) (β : ℝ) : Antitone (R.expDef_6 x β) := fun s _ hst =>
  le_inf inf_le_left (R.convex_measure_le_lem_2754 hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem convex_measure_eq_lem_5198 (hx : Q x) (β : ℝ) : R.T.CoreArithmeticNs2624 (Set.range (R.expDef_6 x β)) (R.convex_measure_eq_lem_4730 x β) ∧
    ∀ φ, R.T.toCoreArithmeticNs3730.MatrixLinearExpansionNs atTop (R.expDef_6 x β) fun _ => R.T.coreArithmeticDef_804 φ (R.convex_measure_eq_lem_4730 x β) :=
  Closed2.tendsto_eq_lem_182 (R.exp_mem_lem_10 hQ hf hp hx β) (R.exp_eq_lem_8 hQ hf hp hx β)
private theorem convex_measure_le_lem_572 (hx : Q x) (β : ℝ) : R.convex_measure_eq_lem_4730 x β ∈ R.T.C Unit := (R.convex_measure_eq_lem_5198 hQ hf hp hx β).1.1
private theorem convex_measure_le_lem_3368 (hx : Q x) (β t : ℝ) : R.convex_measure_eq_lem_4730 x β ≤ R.expDef_6 x β t :=
  (R.convex_measure_eq_lem_5198 hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem convex_measure_eq_lem_3648 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.coeffAbsSumDef (R.convex_measure_eq_lem_4730 x β) φ = φ * IsAbsLePred54 x.norm β := by
  refine tendsto_nhds_unique (Closed2.tendsto_eq_lem_460 (R.convex_measure_le_lem_572 hQ hf hp hx β) (R.convex_measure_le_lem_3368 hQ hf hp hx β)
    ((R.convex_measure_eq_lem_5198 hQ hf hp hx β).2 φ)) (((tendsto_eq_lem_584 x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, expDef_6, R.convex_measure_eq_lem_6990 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).combinatorics_graph_eq_lem_6066 (Real.exp_pos t)]
theorem convex_measure_eq_lem_5324 (hx : Q x) (β : ℝ) :
    R.T.ConvexMeasureNs26 (R.convex_measure_eq_lem_4730 x β) ∧ R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 x β) = IsAbsLePred54 x.norm β := by
  have e : R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 x β) = IsAbsLePred54 x.norm β := (R.convex_measure_eq_lem_3648 hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(Closed2.convex_measure_iff_lem_190 (R.convex_measure_le_lem_572 hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.convex_measure_eq_lem_3648 hQ hf hp hx β hφ], e⟩
  rw [Closed2.matrix_mem_lem_262]
  exact (R.convex_measure_le_lem_3368 hQ hf hp hx β 0).trans inf_le_left
theorem exp_lt_lem_10 (hx : Q x) : Antitone (R.convex_measure_eq_lem_4730 x) := fun β β' h =>
  (R.convex_measure_eq_lem_5198 hQ hf hp hx β).1.2.2 _ (R.convex_measure_le_lem_572 hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.convex_measure_le_lem_3368 hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed2.convex_measure_le_lem_3892
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem log_eq_lem_204 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.convex_measure_eq_lem_4730 (x.tensorLiouvilleDef_6 ξ) (ξ * β) = R.convex_measure_eq_lem_4730 x β := by
  have e : R.expDef_6 (x.tensorLiouvilleDef_6 ξ) (ξ * β) = R.expDef_6 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, expDef_6, ConvexMeasureNs406.core_arithmetic_eq_lem_11424, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [convex_measure_eq_lem_4730, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem convex_measure_le_lem_3222 (β : ℝ) : R.convex_measure_eq_lem_4730 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.convex_measure_eq_lem_5324 hQ hf hp hQ.zero β
  rw [ConvexMeasureNs406.abs_eq_zero_lem_434, integrable_le_lem_8] at hr
  split_ifs at hr ⊢
  · refine (hP.abs_le_lem_12 Closed2.card_eq_zero_lem_52.1 ?_ ?_).trans (Closed2.matrix_mem_lem_262 _)
    · rw [Closed2.matrix_mem_lem_262]; exact (R.convex_measure_le_lem_3368 hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, Closed2.card_eq_zero_lem_52.2]; simp
  · exact (Closed2.convex_measure_eq_zero_lem_876.1.abs_le_lem_12 hP bot_le (by rw [hr, Closed2.convex_measure_eq_zero_lem_876.2])).symm
theorem convex_measure_eq_lem_6252 (hx : Q x) : R.T.ConvexMeasureNs488 (Set.range fun β => R.T.tensorPower (-β) (R.convex_measure_eq_lem_4730 x β)) (R.U x) := by
  have hr := R.convex_measure_eq_lem_5324 hQ hf hp hx
  have hi : ∀ b, R.T.artinGaloisDef_56 (R.convex_measure_eq_lem_4730 x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      IsAbsLePred54 x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, core_arithmetic_eq_lem_15176⟩ := Closed2.card_integral_exists_of_integrable_lem (fun b => (hr b).1) (R.exp_lt_lem_10 hQ hf hp hx)
    ((integrable_integral_eq_zero_lem x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.convex_measure_eq_lem_4730 x b ≤ R.T.tensorPower b (R.U x) := by
      simpa [expDef_6, ConvexMeasureNs406.convex_measure_eq_lem_7410] using (R.convex_measure_le_lem_3368 hQ hf hp hx b 0).trans inf_le_right
    calc R.T.tensorPower (-b) (R.convex_measure_eq_lem_4730 x b) ≤ R.T.tensorPower (-b) (R.T.tensorPower b (R.U x)) :=
          (Closed2.submodule_abs_le_lem_32 _ (R.convex_measure_le_lem_572 hQ hf hp hx b) (R.T.submodule_lt_lem_10 _ _ hU)).2 h1
      _ = R.U x := by rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ hU, neg_add_cancel, Closed2.convex_measure_mem_lem_46 hU])
  have h0 := (R.convex_measure_eq_zero_lem_1046 hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have abs_sum_le_lem_246 : R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = 0 := by
    rw [core_arithmetic_eq_lem_15176]; exact (integral_congr_ae (.of_forall hi)).trans (integral_eq_zero_lem_32 _)
  obtain rfl : n = R.U x := by
    by_contra coeff_ne_zero_of_val_lem
    exact (R.T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.convex_measure_mem_lem_134 hx⟩ from
      lt_of_le_of_ne le fun h => coeff_ne_zero_of_val_lem (congrArg Subtype.val h))).ne (abs_sum_le_lem_246.trans h0.symm)
  exact hs
theorem convex_measure_eq_lem_4014 (a : R.T.ConvexMeasureNs1594 (SchemesCurvesNs400 N)) (ha : ∀ (g : SchemesCurvesNs400 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : SchemesCurvesNs400 N) (hx : Q x) (β : ℝ) : a.app g (R.convex_measure_eq_lem_4730 x β) = R.convex_measure_eq_lem_4730 (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [Closed2.matrix_mem_lem_262] using a.o g Unit
  have e : a.app g '' Set.range (R.expDef_6 x β) = Set.range (R.expDef_6 (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, expDef_6, expDef_6, a.convex_measure_prop_lem_8 g (R.matrix_mem_lem_52 hQ hf hp) (R.T.submodule_lt_lem_10 _ _ (R.mem _ hs)),
      a.tensorPower _ _ _ (R.mem _ hs), ha g _ hs, ConvexMeasureNs406.convex_measure_eq_lem_5404, ho]
  have h := a.convex_measure_prop_lem_64 g (by rintro _ ⟨t, rfl⟩; exact R.exp_mem_lem_10 hQ hf hp hx β t) (R.convex_measure_eq_lem_5198 hQ hf
      hp hx β).1
  rw [e] at h
  refine h.convex_measure_mem_lem_14 ?_
  rw [convex_measure_eq_lem_4730, Closed2.IsWittSubspaceExistsPred284]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendsto_eq_of_matrix_lem_14 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → ConvexMeasureNs406 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.expDef_6 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (y i) (b i)) φ)) :=
  Closed2.tendsto_eq_lem_460 (Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => R.convex_measure_le_lem_572 hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => CoreArithmeticNs170.Sub.abs_le_lem_1920 _ (R.convex_measure_le_lem_3368 hQ hf hp (hy i) (b i) t))
    (Closed2.core_arithmetic_eq_of_matrix_lem_522 v fun i => (R.convex_measure_eq_lem_5198 hQ hf hp (hy i) (b i)).2 φ)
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
  have ho := R.matrix_mem_lem_52 hQ hf hp
  have hs : ∀ {y : ConvexMeasureNs406 N}, Q y → ∀ t, Q (y.tensorLiouvilleDef_6 (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (inf_place_fld_8 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.tensorPower p.2 (R.U ((x p.1.1).tensorLiouvilleDef_6 (Real.exp
      p.1.2)))
  let V' : (inf_place_fld_8 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.tensorPower (c * p.2) (R.U ((x' p.1.1).tensorLiouvilleDef_6 (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : CoreArithmeticNs3316 ℤ _ ι) => CoreArithmeticNs3316.convex_measure_eq_of_matrix_lem_130 R.T.toConvexMeasureNs1682
      R.T.toConvexMeasureNs1682 V V'
    (fun p => Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hs (hx _) _))) (fun p => Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α core_arithmetic_eq_lem_15176 =>
    R.convex_measure_prop_of_matrix_lem_40 hQ (fun p : inf_place_fld_8 × ℝ => (x p.1).tensorLiouvilleDef_6 (Real.exp p.2)) (fun p => (x' p.1).tensorLiouvilleDef_6
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', ConvexMeasureNs406.convex_measure_eq_lem_7410]⟩ c
      (fun v a β core_arithmetic_eq_lem_15176 => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) core_arithmetic_eq_lem_15176) hc v core_arithmetic_eq_lem_15176
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.expDef_6 (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.coeffAbsSumDef (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.expDef_6 (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := CoreArithmeticNs3316.fin_place_eq_of_prime_spectrum_lem (R := ℤ) (((a₀, 0), φ) : (inf_place_fld_8 × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := CoreArithmeticNs3316.core_arithmetic_eq_of_matrix_lem_494 v
      (fun i => .IsMatrixIffPred12 1 (.gen (((a₀, 0), 0) : (inf_place_fld_8 × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, h₀, h₀', Real.exp_zero, ConvexMeasureNs406.convex_measure_eq_lem_7410, R.U_zero,
      mul_zero, Closed2.convex_measure_mem_lem_46 ho, CoreArithmeticNs3730.matrix_linear_eq_lem_12718] at h
    simp only [Closed2.coeffAbsSumDef, expDef_6, hm, Closed2.convex_measure_eq_lem_7308 _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_eq_of_matrix_lem_14 hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendsto_eq_of_matrix_lem_14 hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end ConvexMeasureNs1674

end PlacedTensorLiouville
