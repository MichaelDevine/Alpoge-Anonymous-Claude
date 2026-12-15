module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1674Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixMem182Part2
import Proofs.WittSubspace.PlacedTensorLiouvillePrimeSmulPart2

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
  ⟨CoreArithmeticModelNs2.coreArithmeticDef_904 (hf.coreArithmeticDef_1278 hQ h).convex_measure_nonempty_lem_12.some⟩

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q)
theorem convex_measure_mem_lem_134 {x : ConvexMeasureNs406 N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed2.convex_measure_mem_lem_46 (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem convex_measure_eq_lem_1156 {x : ConvexMeasureNs406 N} (hx : Q x) (hf : CoreArithmeticNs134 Q f) (ϑ : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-ϑ) (R.U x)) = ϑ := by
  simpa [WittSubspaceNs1120.prod_eq_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem_2216] using (R.value (WittSubspaceNs1120.prod_eq_lem_8 (fun _ : Unit => x) fun _ => ϑ)
    (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem convex_measure_eq_lem_5898 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ R.T.tensorPower (-β') (R.U x')) = f (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') := by
  rw [← R.value _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'), CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, CoreArithmeticNs170.Sub.matrix_eq_lem_2682]
theorem core_arithmetic_eq_lem_324 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.tensorPower (-ϑ) (R.U x'))).toReal = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ := by
  have e := R.convex_measure_eq_lem_5898 hx hx' 0 ϑ
  rw [neg_zero, Closed2.convex_measure_mem_lem_46 (R.mem x hx), hf.core_arithmetic_eq_lem_23144 hx hx', sub_zero, add_zero] at e
  rw [Closed2.core_arithmetic_eq_lem_10086 (R.convex_measure_mem_lem_134 hx) (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx')), e, R.convex_measure_eq_lem_1156 hx' hf]
private theorem convex_measure_eq_lem_7466 {x : ConvexMeasureNs406 N} (hx : Q x) (s : ℝ) :
    (ConvexMeasureNs1242.shift s (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit)).1 = R.T.tensorPower (-s) (R.U x) := by
  have e := R.T.prop_fld_156 (-s) ⟨_, R.convex_measure_mem_lem_134 hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem combinatorics_graph_prop_of_card_lem {x : ConvexMeasureNs406 N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) ≤ ConvexMeasureNs1242.shift s ⟨_, R.convex_measure_mem_lem_134 hx⟩ := by
  exact ((Closed2.convex_measure_mem_lem_46 (R.mem x hx)).symm.le.trans (Closed2.convex_measure_le_lem_3892 (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.convex_measure_eq_lem_7466 hx s).ge
private theorem convex_measure_eq_lem_7428 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) (r : ℝ) :
    ConvexMeasureNs2062.rel (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩) = f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' r) - r := by
  have m := ConvexMeasureNs1682.convex_measure_eq_lem_3024 (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩)
  have e := R.core_arithmetic_eq_lem_324 hx hx' hf r
  rw [Closed2.core_arithmetic_eq_lem_10086 (R.convex_measure_mem_lem_134 hx) (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.convex_measure_eq_lem_7466 hx'] at m
  change R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x) - R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x ⊓ (ConvexMeasureNs1242.shift r _ : R.T.L Unit).1) = _
  rw [R.convex_measure_eq_lem_7466 hx']
  linarith
private theorem integrable_eq_lem_112 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (hf : CoreArithmeticNs134 Q f) {d : ℝ}
    (h : ∀ r, f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' r) - r ≤ integralDef_20 d r) : IntegrableOn (fun r =>
      ConvexMeasureNs2062.rel (⟨_, R.convex_measure_mem_lem_134 hx⟩ : R.T.L Unit) (ConvexMeasureNs1242.shift r ⟨_, R.convex_measure_mem_lem_134 hx'⟩)) (Set.Ioi 0) := by
  refine integrable_prop_lem_10 (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, ConvexMeasureNs1242.shift_add]
    exact (ConvexMeasureNs1242.shift r).monotone (R.combinatorics_graph_prop_of_card_lem hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (ConvexMeasureNs2062.convex_measure_le_lem_2072 inf_le_left)
  · exact (R.convex_measure_eq_lem_7428 hx hx' hf r).trans_le (h r)
include hQ in
theorem convex_measure_eq_zero_lem_1046 (hf : CoreArithmeticNs134 Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) ≤ ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ) {x : ConvexMeasureNs406 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x) = 0 := by
  have hb : (ConvexMeasureNs1242.base : R.T.L Unit) = ⟨_, R.convex_measure_mem_lem_134 hQ.zero⟩ :=
    Subtype.ext ((CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.convex_measure_mem_lem_134 hx⟩, fun s hs => R.combinatorics_graph_prop_of_card_lem hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrable_eq_lem_112 hx hQ.zero hf fun r => (hQ.core_arithmetic_le_lem_5320 hp hx r).1
  · exact hb ▸ R.integrable_eq_lem_112 hQ.zero hx hf fun r => (hQ.core_arithmetic_le_lem_5320 hp hx r).2
  · simpa [Closed2.convex_measure_mem_lem_46 (R.mem x hx)] using R.convex_measure_eq_lem_1156 hx hf 0
include hQ in
theorem convex_measure_eq_zero_lem_962 (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) {x : ConvexMeasureNs406 N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U x) = 0 :=
  R.convex_measure_eq_zero_lem_1046 hQ hf.witt_subspace_eq_of_mvpoly_poly_lem_350 (fun I x x' ϑ => CoreArithmeticModelNs2.core_arithmetic_le_lem_1290 h hf I x x' ϑ) hx
include hQ in
private theorem convex_measure_eq_lem_400 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => R.T.tensorPower (-s.β i) (R.U (s.x i)))) = f (s.coreArithmeticDef_804 φ) := by
  rw [← R.value _ (WittSubspaceNs1120.core_arithmetic_prop_lem_3126 hQ.zero hx φ)]
  have e : (fun i => R.T.tensorPower (-(s.coreArithmeticDef_804 φ).β i) (R.U ((s.coreArithmeticDef_804 φ).x i))) =
      Sum.elim (fun i => R.T.tensorPower (-s.β i) (R.U (s.x i))) fun _ => R.T.tensorPower φ R.T.o := by
    funext i; rcases i with i | i <;> simp [WittSubspaceNs1120.coreArithmeticDef_804, R.U_zero]
  rw [e, show (s.coreArithmeticDef_804 φ).v = Matrix.fromCols s.v 1 from rfl, CoreArithmeticNs170.Sub.matrix_eq_lem_180, CoreArithmeticNs170.Sub.card_eq_lem_486, Closed2.coreArithmeticDef_804,
    Closed2.convex_measure_eq_lem_7308 _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem convex_measure_prop_of_matrix_lem_40 {inf_place_fld_8 : Type} (x x' : inf_place_fld_8 → ConvexMeasureNs406 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∧ x' a = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → inf_place_fld_8) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (core_arithmetic_eq_lem_15176 : CoreArithmeticEvalNs v) (a : κ → inf_place_fld_8) (β : κ → ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (c * β i) (R.U (x' (a i)))) =
      c * R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : inf_place_fld_8 → ConvexMeasureNs406 N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => R.T.tensorPower (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 (hy _))
  have key : ∀ φ, R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.coreArithmeticDef_804 (c * φ) (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (c * β i) (R.U (x' (a i))))) =
      c * R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.T.tensorPower (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.convex_measure_eq_lem_400 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.convex_measure_eq_lem_400 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : IsMatrixMatrixExistsPred18 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [WittSubspaceNs1120.coreArithmeticDef_804]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [WittSubspaceNs1120.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((Closed2.tendsto_eq_lem_68 (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((Closed2.tendsto_eq_lem_68 (mem x hx _)).const_mul c)
include hQ in
theorem convex_measure_eq_lem_5202 (hf : CoreArithmeticNs134 Q f) :
    ∃ a : R.T.ConvexMeasureNs1594 (SchemesCurvesNs400 N), ∀ (g : SchemesCurvesNs400 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.convex_measure_eq_lem_5202 _ R.gen (Γ := SchemesCurvesNs400 N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [ConvexMeasureNs406.ideal_eq_lem_112])
    (fun g h p => by simp [ConvexMeasureNs406.move_mul]) (fun g ρ κ _ _ v p core_arithmetic_eq_lem_15176 => by
      simpa using R.convex_measure_prop_of_matrix_lem_40 hQ (fun o : Option {x // Q x} => o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 Subtype.val)
        (fun o => (o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764 _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v core_arithmetic_eq_lem_15176 (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hQ.zero⟩, 0), by simp [R.U_zero, Closed2.convex_measure_mem_lem_46 ho], fun g => by
      simp [ConvexMeasureNs406.combinatorics_graph_eq_lem_5764, R.U_zero, Closed2.convex_measure_mem_lem_46 ho]⟩
    (fun t p => ⟨(p.1, t + p.2), Closed2.core_arithmetic_eq_lem_15122 _ _ (R.mem _ p.1.2),
      fun g => Closed2.core_arithmetic_eq_lem_15122 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [Closed2.convex_measure_mem_lem_46 (R.mem _ hx), Closed2.convex_measure_mem_lem_46 (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : WittSubspaceNs1120 N Unit Bool, s.CoreArithmeticModelNs Q → (s.combinatorics_graph_eq_lem_4342 true q t).CoreArithmeticModelNs Q → f (s.combinatorics_graph_eq_lem_4342 true q t) = f s)
include H
include hQ
private theorem convex_measure_eq_lem_1620 {x x' : ConvexMeasureNs406 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ (R.T.tensorPower (-(β' + t)) (R.U x')).smul q) =
      R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.T.tensorPower (-β) (R.U x) ⊔ R.T.tensorPower (-β') (R.U x')) := by
  have core_arithmetic_eq_lem_15176 : ((WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β').combinatorics_graph_eq_lem_4342 true q t).CoreArithmeticModelNs Q :=
    ⟨fun b => by cases b <;> simpa [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, WittSubspaceNs1120.IsCoreArithmeticEqPred2], fun _ => ⟨false, fun _ => by simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, WittSubspaceNs1120.IsCoreArithmeticEqPred2]⟩⟩
  rw [R.convex_measure_eq_lem_5898 hx hx', ← H _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β') core_arithmetic_eq_lem_15176, ← R.value _ core_arithmetic_eq_lem_15176, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  simp [WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, WittSubspaceNs1120.IsCoreArithmeticEqPred2, CoreArithmeticNs170.Sub.matrix_eq_lem_2682, CoreArithmeticNs170.Sub.matrix_eq_lem_1974, CoreArithmeticNs170.Sub.matrix_iff_lem]
private theorem convex_measure_eq_lem_5224 {x : ConvexMeasureNs406 N} (hx : Q x) : R.T.HasHasseSchmidtDerivationKernel q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.tensorPower (-t) (R.U x)).smul q ∈ R.T.C Unit := Closed2.witt_subspace_mem_lem_540 q (R.T.submodule_lt_lem_10 _ _ hU)
  have le : (R.T.tensorPower (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.convex_measure_eq_lem_1620 hQ H hx hx 0 0
    simp only [neg_zero, zero_add, Closed2.convex_measure_mem_lem_46 hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.tensorPower (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, CoreArithmeticNs170.Sub.matrix_iff_lem]
      exact R.T.matrix_mem_fld _ _ (Closed2.tendsto_mem_lem_8 _ (R.convex_measure_mem_lem_134 hx)) _ (R.convex_measure_mem_lem_134 hx)
    exact le_sup_right.trans (Closed2.matrix_linear_eq_lem_7400 (R.convex_measure_mem_lem_134 hx) hAB le_sup_left v.le).ge
  have e : (R.T.tensorPower (-t) (R.U x)).smul q = R.U x := le_antisymm le (Closed2.convex_measure_le_lem_3230 hU hA fun φ => by
    refine (Closed2.core_arithmetic_le_lem_3282 _ _).trans (Closed2.matrix_linear_eq_lem_7400 (Closed2.core_arithmetic_le_lem_6302 _ hA) (Closed2.core_arithmetic_le_lem_6302 _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.convex_measure_eq_lem_1620 hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, Closed2.convex_measure_mem_lem_46 hU, R.U_zero] at v
    simp only [Closed2.coreArithmeticDef_804, CoreArithmeticNs170.Sub.matrix_mem_lem_262, sup_comm _ (R.T.tensorPower (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.tensorPower t) e, Closed2.witt_subspace_eq_lem_2484 t q (R.T.submodule_lt_lem_10 _ _ hU), ← Closed2.core_arithmetic_eq_lem_15122 _ _ hU, add_neg_cancel,
    Closed2.convex_measure_mem_lem_46 hU]
private theorem prime_eq_lem_144 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.tensorPower t S :=
  (Closed2.HasHasseSchmidtDerivationKernel.witt_subspace_prop_lem_246 (R.U_zero ▸ R.convex_measure_eq_lem_5224 hQ H hQ.zero) R.gen
    (fun p => (R.convex_measure_eq_lem_5224 hQ H p.1.2).tensorPower p.2) hS).eq
end Scalar
end ConvexMeasureNs1674
theorem ConvexMeasureNs1674.witt_subspace_eq_zero_of_prime_lem_2 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 Q (Δ ℓ)) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) :
    R.T.MatrixLinearNs ℓ :=
  Closed2.witt_subspace_eq_of_prime_lem_120 (fun _ hS => R.prime_eq_lem_144 hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.convex_measure_prop_of_prime_lem.prime ℓ hℓ s true hs hs') hS) hℓ
theorem ConvexMeasureNs1674.coreArithmeticDef_1008 (R : ConvexMeasureNs1674 Q J) (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) : R.T.MatrixStruct90 := by
  intro ι _ _ S hS q hq
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem, R.prime_eq_lem_144 hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, Closed2.convex_measure_mem_lem_46 hS]
set_option linter.unusedVariables false in
theorem CoreArithmeticModelNs2.combinatorics_graph_le_lem_32 (hQ : CoreArithmeticModelNs6 Q) (h : IsModel Q J Δ) (hf : CoreArithmeticModelNs2 Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (x' : κ → ConvexMeasureNs406 N) (hs : s.CoreArithmeticModelNs Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1062 (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_7954 (hx' i) (hs.1 i), hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (WittSubspaceNs1120.abs_eq_lem_616 (hs.1 i) (hx' i) 0 0)

end PlacedTensorLiouville
