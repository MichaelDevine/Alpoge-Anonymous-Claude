module

public import Proofs.CoreArithmetic.CoreArithmeticNs3334CombinatoricsGraphNs772
public import Proofs.CoreArithmetic.CoreArithmeticNs3334JoinCoreArithmeticLe
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

variable {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I : Finset matrixDef_658} (F : MatrixStruct58 r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def PolynomialRingsNs1532 (u : F.C) : Prop := u = F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ u = F.mvpoly_poly_ideal_mem_lem_34 x b
def IsMatrixCardExistsPred (τ : F.R) : Prop := τ = F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ τ = F.sτ x b

theorem card_eventually_lem (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.core_arithmetic_prop_of_matrix_lem_18 (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.tensor_liouville_eq_of_matrix_lem _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem core_arithmetic_prop_of_matrix_lem_18 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, PolynomialRingsNs1532 F (a i)) (v : Matrix μ ι ℚ) :
    IsMatrixExpCardLePred F.r (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a v := fun c hc => F.core_arithmetic_prop_of_matrix_lem_18 a v c hc ha

theorem core_arithmetic_prop_of_matrix_lem_22 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsMatrixCardExistsPred F (b k)) (v : Matrix κ μ ℚ) :
    CoreArithmeticJoinNs2 F.r (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) b v := fun c hc => F.core_arithmetic_prop_of_matrix_lem_22 b v c hc hb

structure CoreArithmeticNs40 {C R : Type} (r : PolynomialRingsNs2058 C R) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C) (fr : F.R → R) : Prop where
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  core_arithmetic_eq_lem_19488 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4 ∘ a) m = F.r.N b a m
  core_arithmetic_prop_lem_1406 : ∀ u, PolynomialRingsNs1532 F u → r.MatrixStruct16 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
  core_arithmetic_prop_lem_3234 : ∀ τ, IsMatrixCardExistsPred F τ → r.CoreArithmeticNs898 (fr τ) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))

variable {F} {C R : Type} {r : PolynomialRingsNs2058 C R} {linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C} {fr : F.R → R} {ρ : CoreArithmeticNs1212 r}

def IsCoreArithmeticExistsPred26 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : ConvexMeasureNs1968 ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PolynomialRingsNs1532 F u ∧ IsMatrixCardExistsPred F τ ∧ U = IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u) ∧ U = card_eq_lem_12 W (fr τ)

theorem core_arithmetic_eq_zero_lem_362 (b : ℝ) : IsNormAbsLePred 0 b = 0 ∨ IsNormAbsLePred 0 b = 1 := by
  unfold IsNormAbsLePred
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace CoreArithmeticNs40
variable (E : CoreArithmeticNs40 F r linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr) (W : ConvexMeasureNs1968 ρ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)))
include E

theorem exp_norm_eq_lem (b : Tag F.R) (a : Tag F.C) : r.mvpoly_poly_eq_lem (b.map fr) (a.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) = F.r.mvpoly_poly_eq_lem b a :=
  congrArg NNReal.toReal (E.core_arithmetic_eq_lem_19488 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem matrix_linear_eq_lem_3426 {a : ι → F.C} (ha : ∀ i, PolynomialRingsNs1532 F (a i)) (q : Matrix μ ι ℚ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (a i))) = F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  rw [CoreArithmeticNs3334.matrix_linear_eq_lem_3426 (fun i => E.core_arithmetic_prop_lem_1406 _ (ha i)), ← E.core_arithmetic_eq_lem_19488]
  rfl

theorem matrix_eq_lem_1646 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsMatrixCardExistsPred F (b k)) (p : Matrix κ μ ℚ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (fr (b k))) =
      Fintype.card μ - F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) p := by
  rw [CoreArithmeticNs3334.matrix_eq_lem_1646 (fun k => E.core_arithmetic_prop_lem_3234 _ (hb k)), ← card_eventually_lem F μ, ← E.core_arithmetic_eq_lem_19488, ← E.core_arithmetic_eq_lem_19488]
  rfl

theorem card_eq_lem_38 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.matrix_eq_lem_1646 W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [matrix_eq_lem_208, F.r.zero] using h

theorem wittMatrixDef_20 (h : CombinatoricsGraphNs402 r₀) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun (_ : Bool) y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) (fun _ y => fr (F.pr (IsCombinatoricsGraphLePred62 x y)))
      fun _ _ => ConvexMeasureNs406.integralDef_18 I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.IsCombinatoricsGraphLePred62 _) fun _ => hx.IsCombinatoricsGraphLePred62 _, ← E.core_arithmetic_eq_lem_19488]
  rfl

theorem core_arithmetic_eq_lem_20268 (h : CombinatoricsGraphNs402 r₀) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) :
    IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ (fun y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) 0 b)) := by
  have h0 : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := ite_eq_left le_rfl
  have hF := E.wittMatrixDef_20 h hx
  have hc : ∀ _ : Bool, linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x 0)) = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (IsCombinatoricsGraphLePred62 x 0)) = fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (ConvexMeasureNs406.integralDef_18 I x x)).eq_or_lt with hσ | hσ
  · have hb := core_arithmetic_le_lem_3158 ρ ⟨fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ (fun y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) 0 b
    rw [h0] at hb
    have hl := matrix_linear_eq_lem_7890 W le_sup_right ((matrix_mem_lem_262 _).le.trans hb.1) (hb.2.trans (matrix_mem_lem_262 _).ge)
    rw [matrix_mem_lem_262, hF.exp_eq_lem_6 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases core_arithmetic_eq_zero_lem_362 b with e | e <;> rw [e] at hl
    · exact .inl (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by simp [hl, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
    · exact .inr (.inl (ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (by simp [hl, E.card_eq_lem_38 W])))
  · have hu : PolynomialRingsNs1532 F (F.mvpoly_poly_ideal_mem_lem_34 x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : IsMatrixCardExistsPred F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.tensor_liouville_eq_lem_96 hc hr ρ E.matrixDef_46 true (Real.sqrt_pos.1 hσ)
        ⟨E.core_arithmetic_prop_lem_1406 _ hu, fun y hy => (E.exp_norm_eq_lem ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.exp_norm_eq_lem ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.tensor_liouville_eq_lem_916 hc hr ρ E.matrixDef_46 true (Real.sqrt_pos.1 hσ)
        ⟨E.core_arithmetic_prop_lem_3234 _ hτ, fun y hy => (E.exp_norm_eq_lem ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.exp_norm_eq_lem ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end CoreArithmeticNs40

variable {W : ConvexMeasureNs1968 ρ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))}

theorem matrix_exists_lem_206 {U : ι → W.N.Sub Unit} (hU : ∀ i, IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, PolynomialRingsNs1532 F (a i)) ∧ det_ne_zero_of_lin_indep_lem q U = det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), PolynomialRingsNs1532 F u ∧ suppSumDef (fun m => q m i) (U i) = suppSumDef v (IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _).trans (le_bot_iff.1 (submodule_matrix_iff_lem_4.2 (le_top.trans (matrix_abs_lt_lem _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, matrix_linear_eq_lem_2706]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha core_arithmetic_eq_lem_15176 using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => core_arithmetic_eq_lem_15176 i⟩

theorem matrix_exists_lem_236 {K : κ → W.N.Sub Unit} (hK : ∀ k, IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, IsMatrixCardExistsPred F (b k)) ∧ polynomial_rings_eq_lem_4394 p K = polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), IsMatrixCardExistsPred F τ ∧
      (K k).tensorLiouvilleDef_10 (fun _ m => p k m) = (card_eq_lem_12 W (fr τ)).tensorLiouvilleDef_10 fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, matrix_linear_eq_lem_248]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (matrix_mem_lem _).trans (matrix_abs_lt_lem _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb core_arithmetic_eq_lem_15176 using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => core_arithmetic_eq_lem_15176 k⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
