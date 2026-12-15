module

public import Proofs.CoreArithmetic.CoreArithmeticNs3334CombinatoricsGraphNs772Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3334JoinCoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2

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
    (F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.core_arithmetic_prop_of_matrix_lem_18 (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← CoreArithmeticNs760.tensor_liouville_eq_of_matrix_lem _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem core_arithmetic_prop_of_matrix_lem_18 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, PolynomialRingsNs1532 F (a i)) (v : Matrix μ ι ℚ) :
    IsMatrixExpCardLePred F.r (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) a v :=
  fun c hc => F.core_arithmetic_prop_of_matrix_lem_18 a v c hc ha

theorem core_arithmetic_prop_of_matrix_lem_22 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsMatrixCardExistsPred F (b k)) (v : Matrix κ μ ℚ) :
    CoreArithmeticJoinNs2 F.r (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) b v :=
  fun c hc => F.core_arithmetic_prop_of_matrix_lem_22 b v c hc hb

structure CoreArithmeticNs40 {C R : Type} (r : PolynomialRingsNs2058 C R) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C) (fr : F.R → R) : Prop where
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  core_arithmetic_eq_lem_19488 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4 ∘ a) m = F.r.N b a m
  core_arithmetic_prop_lem_1406 : ∀ u, PolynomialRingsNs1532 F u → r.MatrixStruct16 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20))
  core_arithmetic_prop_lem_3234 : ∀ τ, IsMatrixCardExistsPred F τ → r.CoreArithmeticNs898 (fr τ) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))

variable {F} {C R : Type} {r : PolynomialRingsNs2058 C R} {linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C} {fr : F.R → R} {ρ : CoreArithmeticNs1212 r}

def IsCoreArithmeticExistsPred26 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : ConvexMeasureNs1968 ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PolynomialRingsNs1532 F u ∧ IsMatrixCardExistsPred F τ ∧ U = IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u) ∧ U = card_eq_lem_12 W (fr τ)

theorem core_arithmetic_eq_zero_lem_362 (b : ℝ) : IsNormAbsLePred 0 b = 0 ∨ IsNormAbsLePred 0 b = 1 := by
  unfold IsNormAbsLePred
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace CoreArithmeticNs40
variable (E : CoreArithmeticNs40 F r linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr) (W : ConvexMeasureNs1968 ρ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)))
include E

theorem exp_norm_eq_lem (b : Tag F.R) (a : Tag F.C) : r.mvpoly_poly_eq_lem (b.map fr) (a.map linear_recurrence_eq_zero_of_submodule_matrix_lem_4) = F.r.mvpoly_poly_eq_lem b a :=
  congrArg _ (E.core_arithmetic_eq_lem_19488 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem matrix_linear_eq_lem_3426 {a : ι → F.C} (ha : ∀ i, PolynomialRingsNs1532 F (a i)) (q : Matrix μ ι ℚ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (a i))) =
      F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  rw [CoreArithmeticNs3334.matrix_linear_eq_lem_3426 (W := W) (fun i => E.core_arithmetic_prop_lem_1406 _ (ha i)) q]
  exact congrArg _ (E.core_arithmetic_eq_lem_19488 (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 a) q)

theorem matrix_eq_lem_1646 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsMatrixCardExistsPred F (b k)) (p : Matrix κ μ ℚ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (fr (b k))) =
      Fintype.card μ - F.r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) p := by
  rw [CoreArithmeticNs3334.matrix_eq_lem_1646 (W := W) (fun k => E.core_arithmetic_prop_lem_3234 _ (hb k)) p, ← card_eventually_lem F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.core_arithmetic_eq_lem_19488 (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) 1)
    (E.core_arithmetic_eq_lem_19488 (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) p)

theorem card_eq_lem_38 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.matrix_eq_lem_1646 W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [polynomial_rings_eq_lem_4394, F.r.zero] using h

theorem wittMatrixDef_20 (h : CombinatoricsGraphNs402 r₀) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun (_ : Bool) y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) (fun _ y => fr (F.pr (IsCombinatoricsGraphLePred62 x y)))
      fun _ _ => ConvexMeasureNs406.integralDef_18 I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.core_arithmetic_eq_lem_19488 _ _ m).trans (F.agree (fun k => ⟨IsCombinatoricsGraphLePred62 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨IsCombinatoricsGraphLePred62 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.IsCombinatoricsGraphLePred62 _) fun _ => hx.IsCombinatoricsGraphLePred62 _)

theorem core_arithmetic_eq_lem_20268 (h : CombinatoricsGraphNs402 r₀) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) :
    IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (W.read Unit
      (ρ.core_arithmetic_prop_lem_2 ⟨fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ (fun y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) 0 b)) := by
  have hI := E.wittMatrixDef_20 h hx
  have hc : ∀ _ : Bool, linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x 0)) = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := fun _ => by simp [IsCombinatoricsGraphLePred62]
  have hr : ∀ _ : Bool, fr (F.pr (IsCombinatoricsGraphLePred62 x 0)) = fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) := fun _ => by simp [IsCombinatoricsGraphLePred62]
  rcases (Real.sqrt_nonneg (ConvexMeasureNs406.integralDef_18 I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := core_arithmetic_le_lem_3158 ρ ⟨fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20), 0⟩ (fun y => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc (IsCombinatoricsGraphLePred62 x y))) 0 b
    have hl := matrix_linear_eq_lem_7890 W le_sup_right (S := ρ.core_arithmetic_prop_lem_2 _ _ 0 b) (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])
      (by simpa [IsCombinatoricsGraphLePred62, CoreArithmeticNs170.Sub.matrix_mem_lem_262] using h2)
    rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262, hI.exp_eq_lem_6 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases core_arithmetic_eq_zero_lem_362 b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [hl, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
    · exact Or.inr (Or.inl (ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (by rw [hl, E.card_eq_lem_38 W])))
  have hs : 0 < combinatoricsGraphDef_620 I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have mvpoly_poly_supp_mem_lem_114 := F.source x b hx hs
  have core_arithmetic_eq_lem_3266 := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.tensor_liouville_eq_lem_96 hc hr ρ E.matrixDef_46 true hG ⟨E.core_arithmetic_prop_lem_1406 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.exp_norm_eq_lem _ _).trans_le (mvpoly_poly_supp_mem_lem_114.kill y hy), mvpoly_poly_supp_mem_lem_114.mass.trans_eq (E.exp_norm_eq_lem _ _).symm⟩ 0]
    rfl
  · rw [← hI.tensor_liouville_eq_lem_916 hc hr ρ E.matrixDef_46 true hG ⟨E.core_arithmetic_prop_lem_3234 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.exp_norm_eq_lem _ _).trans_le (core_arithmetic_eq_lem_3266.kill y hy), core_arithmetic_eq_lem_3266.mass.trans_eq (E.exp_norm_eq_lem _ _).symm⟩ 0]
    rfl
end CoreArithmeticNs40

variable {W : ConvexMeasureNs1968 ρ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (F.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) (fr (F.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20))}

theorem matrix_exists_lem_206 {U : ι → W.N.Sub Unit} (hU : ∀ i, IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, PolynomialRingsNs1532 F (a i)) ∧
      det_ne_zero_of_lin_indep_lem q U = det_ne_zero_of_lin_indep_lem q' fun i => IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (a i)) := by
  have : ∀ i, ∃ u v, PolynomialRingsNs1532 F u ∧ suppSumDef (fun m => q m i) (U i) = suppSumDef v (IsAbsExistsPred156 W (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, suppSumDef, CoreArithmeticNs170.Sub.matrix_eq_lem_58]; exact (CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54 _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, matrix_linear_eq_lem_2706]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha core_arithmetic_eq_lem_15176 using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => core_arithmetic_eq_lem_15176 i⟩

theorem matrix_exists_lem_236 {K : κ → W.N.Sub Unit} (hK : ∀ k, IsCoreArithmeticExistsPred26 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, IsMatrixCardExistsPred F (b k)) ∧
      polynomial_rings_eq_lem_4394 p K = polynomial_rings_eq_lem_4394 p' fun k => card_eq_lem_12 W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), IsMatrixCardExistsPred F τ ∧
      tensorLiouvilleDef_10 (fun _ m => p k m) (K k) = tensorLiouvilleDef_10 (fun _ m => v m) (card_eq_lem_12 W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, matrix_linear_eq_lem_248]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (CoreArithmeticNs170.Sub.matrix_mem_lem _).trans (CoreArithmeticNs170.Sub.matrix_abs_lt_lem _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb core_arithmetic_eq_lem_15176 using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => core_arithmetic_eq_lem_15176 k⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
