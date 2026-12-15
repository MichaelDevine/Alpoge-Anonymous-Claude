module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1674
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixMem182
import Proofs.WittSubspace.PlacedTensorLiouvillePrimeSmul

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

theorem convex_measure_mem_lem_392 (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) : Nonempty (ConvexMeasureNs1674 Q f) :=
  (hf.coreArithmeticDef_1278 hQ h).convex_measure_nonempty_lem_12.map CoreArithmeticModelNs2.coreArithmeticDef_904

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q)
theorem convex_measure_mem_lem_134 {x : ConvexMeasureNs406 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed2.convex_measure_mem_lem_46 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem convex_measure_eq_lem_1156 {x : ConvexMeasureNs406 N} (hx : Q x) (hf : CoreArithmeticNs134 Q f) (ϑ : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-ϑ) (R.U x)) = ϑ := by
  have := R.value (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : Unit => x) fun _ => ϑ) (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [WittSubspaceNs1120.prod_eq_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem_2216] using this
private theorem convex_measure_eq_lem_5898 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ R.T.tensorPower (-β') (R.U x')) = f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') := by
  rw [← R.value _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'), CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  exact congrArg _ (congrArg₂ _ (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _).symm (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _).symm)
theorem core_arithmetic_eq_lem_324 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.tensorPower (-ϑ) (R.U x'))).toReal = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ := by
  have := R.convex_measure_eq_lem_5898 hx hx' 0 ϑ
  rw [neg_zero, Closed2.convex_measure_mem_lem_46 (R.mem x hx)] at this
  rw [Closed2.core_arithmetic_eq_lem_10086 (R.convex_measure_mem_lem_134 hx) (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx')), this, R.convex_measure_eq_lem_1156 hx' hf]
  rfl
private theorem convex_measure_eq_lem_7428 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) (r : ℝ) :
    ConvexMeasureNs2062.rel (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩) = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' r) - r := by
  have e : (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩ : R.T.L Unit) = ⟨_, Closed2.tendsto_mem_lem_8 (-r) (R.convex_measure_mem_lem_134 hx')⟩ :=
    Subtype.ext ((R.T.prop_fld_156 (-r) ⟨_, R.convex_measure_mem_lem_134 hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) ⟨_, Closed2.tendsto_mem_lem_8 (-r) (R.convex_measure_mem_lem_134 hx')⟩
  rw [← R.core_arithmetic_eq_lem_324 hx hx' hf, Closed2.core_arithmetic_eq_lem_10086 (R.convex_measure_mem_lem_134 hx) (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx')), e, ConvexMeasureNs2062.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrable_eq_lem_112 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) {d : ℝ}
    (h : ∀ r, f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' r) - r ≤ integralDef_20 d r) : IntegrableOn (fun r =>
      ConvexMeasureNs2062.rel (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩)) (Set.Ioi 0) := by
  simp only [R.convex_measure_eq_lem_7428 hx hx' hf]
  refine integrable_prop_lem_10 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.core_arithmetic_le_lem_5824 hx hx' r)) h
  simp only [← R.core_arithmetic_eq_lem_324 hx hx' hf]
  exact ENNReal.toReal_mono (Closed2.matrix_linear_ne_lem_138 (R.convex_measure_mem_lem_134 hx) (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx')))
    (R.T.convex_measure_le_lem_3936 _ (Closed2.convex_measure_le_lem_3892 (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem convex_measure_eq_zero_lem_1046 (hf : CoreArithmeticNs134 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ) {x : ConvexMeasureNs406 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x) = 0 := by
  have e : (ConvexMeasureNs1242.base : R.T.L Unit) = ⟨_, R.convex_measure_mem_lem_134 hQ.zero⟩ :=
    Subtype.ext ((CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.convex_measure_mem_lem_134 hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := Closed2.convex_measure_le_lem_3892 (neg_nonpos.2 hs) (R.mem x hx)
    rwa [Closed2.convex_measure_mem_lem_46 (R.mem x hx), R.T.prop_fld_156 (-s) ⟨_, R.convex_measure_mem_lem_134 hx⟩, neg_neg] at this
  · exact e ▸ R.integrable_eq_lem_112 hx hQ.zero hf fun r => (hQ.core_arithmetic_le_lem_5320 hp hx r).1
  · exact e ▸ R.integrable_eq_lem_112 hQ.zero hx hf fun r => (hQ.core_arithmetic_le_lem_5320 hp hx r).2
  · simpa only [neg_zero, Closed2.convex_measure_mem_lem_46 (R.mem x hx)] using R.convex_measure_eq_lem_1156 hx hf 0
include hQ in
theorem convex_measure_eq_zero_lem_962 (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) {x : ConvexMeasureNs406 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x) = 0 :=
  R.convex_measure_eq_zero_lem_1046 hQ hf.witt_subspace_eq_of_mvpoly_poly_lem_350 (hf.core_arithmetic_le_lem_1290 h) hx
include hQ in
private theorem convex_measure_eq_lem_400 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => R.T.tensorPower (-s.β i) (R.U (s.x i)))) = f (s.coreArithmeticDef_804 φ) := by
  rw [← R.value _ (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hQ.zero hx φ), Closed2.coreArithmeticDef_804, Closed2.convex_measure_eq_lem_7308 _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← CoreArithmeticNs170.Sub.card_eq_lem_486, ← CoreArithmeticNs170.Sub.matrix_eq_lem_180]
  congr 2
  funext i
  cases i <;> simp [WittSubspaceNs1120.coreArithmeticDef_804, R.U_zero]
include hQ in
theorem convex_measure_prop_of_matrix_lem_40 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (core_arithmetic_eq_lem_15176 : CoreArithmeticEvalNs v) (a : κ → inf_place_fld_8) (β : κ → ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (c * β i) (R.U (x' (a i)))) =
      c * R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => Closed2.tendsto_mem_lem_8 (β i) (R.convex_measure_mem_lem_134 (hx (a i)))
  have hL' := R.T.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => Closed2.tendsto_mem_lem_8 (c * β i) (R.convex_measure_mem_lem_134 (hx' (a i)))
  refine tendsto_nhds_unique ((Closed2.tendsto_eq_lem_68 hL').comp (tendsto_id.const_mul_atTop hc))
    (((Closed2.tendsto_eq_lem_68 hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.convex_measure_eq_lem_400 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.convex_measure_eq_lem_400 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, WittSubspaceNs1120.coreArithmeticDef_804]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem convex_measure_eq_lem_5202 (hf : CoreArithmeticNs134 Q f) :
    ∃ a : R.T.ConvexMeasureNs1594 (SchemesCurvesNs400 N), ∀ (g : SchemesCurvesNs400 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.convex_measure_eq_lem_5202 _ R.gen
    (fun (g : SchemesCurvesNs400 N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α core_arithmetic_eq_lem_15176 => by
      simpa only [one_mul] using R.convex_measure_prop_of_matrix_lem_40 hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764 _⟩ 1
        (fun v a β core_arithmetic_eq_lem_15176 => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, core_arithmetic_eq_lem_15176⟩ g.2)
        one_pos v core_arithmetic_eq_lem_15176 (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (Closed2.convex_measure_mem_lem_46 (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [ConvexMeasureNs406.combinatorics_graph_eq_lem_5764]
      exact (Closed2.convex_measure_mem_lem_46 (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), Closed2.core_arithmetic_eq_lem_15122 _ _ (R.mem _ p.1.2),
      fun g => Closed2.core_arithmetic_eq_lem_15122 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [Closed2.convex_measure_mem_lem_46 (R.mem _ hx), Closed2.convex_measure_mem_lem_46 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : WittSubspaceNs1120 N Unit Bool, s.CoreArithmeticModelNs Q → (s.combinatorics_graph_eq_lem_4342 true q t).CoreArithmeticModelNs Q → f (s.combinatorics_graph_eq_lem_4342 true q t) = f s)
include H
private theorem convex_measure_eq_lem_1620 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ (R.T.tensorPower (-(β' + t)) (R.U x')).smul q) =
      R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ R.T.tensorPower (-β') (R.U x')) := by
  have hs := WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'
  have hs' : ((WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β').combinatorics_graph_eq_lem_4342 true q t).CoreArithmeticModelNs Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.convex_measure_eq_lem_5898 hx hx', ← H _ hs hs', ← R.value _ hs', CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188, CoreArithmeticNs170.Sub.matrix_iff_lem, ← CoreArithmeticNs170.Sub.matrix_eq_lem_1974]
  simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, WittSubspaceNs1120.IsCoreArithmeticEqPred2, CoreArithmeticNs170.Sub.matrix_eq_lem_2682]
include hQ
private theorem convex_measure_eq_lem_5224 {x : ConvexMeasureNs406 N} (hx : Q x) : R.T.HasHasseSchmidtDerivationKernel q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.convex_measure_mem_lem_134 hx
  have hA := Closed2.witt_subspace_mem_lem_540 q (R.T.submodule_lt_lem_10 (-t) _ hC)
  have h₁ : (R.T.tensorPower (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.convex_measure_eq_lem_1620 H hx hx 0 0
    rw [neg_zero, zero_add, Closed2.convex_measure_mem_lem_46 hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (Closed2.matrix_linear_eq_lem_7400 hL
      (R.T.matrix_mem_fld _ _ (Closed2.tendsto_mem_lem_8 _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.tensorPower (-t) (R.U x)).smul q := Closed2.convex_measure_le_lem_3230 hC hA fun φ => by
    have e := R.convex_measure_eq_lem_1620 H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, Closed2.convex_measure_mem_lem_46 hC, R.U_zero, ← CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (Closed2.matrix_linear_eq_lem_7400 (Closed2.core_arithmetic_le_lem_6302 φ hA) (Closed2.core_arithmetic_le_lem_6302 φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [Closed2.witt_subspace_eq_lem_2484 _ _ (R.T.submodule_lt_lem_10 _ _ hC), ← Closed2.core_arithmetic_eq_lem_15122 _ _ hC, add_neg_cancel, Closed2.convex_measure_mem_lem_46 hC]
private theorem prime_eq_lem_144 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.tensorPower t S :=
  ((R.U_zero ▸ R.convex_measure_eq_lem_5224 hQ H hQ.zero : R.T.HasHasseSchmidtDerivationKernel q t R.T.o).witt_subspace_prop_lem_246 R.gen
    (fun p => (R.convex_measure_eq_lem_5224 hQ H p.1.2).tensorPower p.2) hS).eq
end Scalar
end ConvexMeasureNs1674
theorem ConvexMeasureNs1674.witt_subspace_eq_zero_of_prime_lem_2 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 Q (Δ ℓ)) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    R.T.MatrixLinearNs ℓ :=
  Closed2.witt_subspace_eq_of_prime_lem_120 (fun _ hS => R.prime_eq_lem_144 hQ (fun s => h.convex_measure_prop_of_prime_lem.prime ℓ hℓ s true) hS) hℓ
theorem ConvexMeasureNs1674.coreArithmeticDef_1008 (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) : R.T.MatrixStruct90 := by
  intro ι _ _ S hS q hq
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem, R.prime_eq_lem_144 hQ (fun s => h.unit s true q hq) hS, Closed2.convex_measure_mem_lem_46 hS]
set_option linter.unusedVariables false in
theorem CoreArithmeticModelNs2.combinatorics_graph_le_lem_32 (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (x' : κ → ConvexMeasureNs406 N) (hs : s.CoreArithmeticModelNs Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (s.x i) (x' i) 0) := by
  have := hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1062 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_7954 (hx' i) (hs.1 i), hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (WittSubspaceNs1120.abs_eq_lem_616 (hs.1 i) (hx' i) _ _)

end PlacedTensorLiouville
