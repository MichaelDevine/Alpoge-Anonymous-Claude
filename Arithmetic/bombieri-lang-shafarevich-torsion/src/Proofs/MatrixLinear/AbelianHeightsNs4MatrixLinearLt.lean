import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNe
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart3

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

namespace MatrixLinearNs1206

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

def IsMatrixLinearLtPred56 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ PolynomialRingsStruct384 (Fin g) :=
  .mk' coreArithmeticDef_1954 fun a b => by ext <;> simp [coreArithmeticDef_1954]

def matrixLinearDef_704 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (IsMatrixLinearLtPred56 g)

theorem matrix_linear_mem_lem_2386 (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ matrixLinearDef_704 X := by
  show coreArithmeticDef_1954 (k • l) ∈ X.lattice
  have e : coreArithmeticDef_1954 (k • l) = k • coreArithmeticDef_1954 l := by ext <;> simp [coreArithmeticDef_1954]
  rw [e]
  exact X.exponent _ (inj_mem_lem_12 l)

noncomputable def SchemesCurvesNs32 : CombinatoricsGraphNs30 g k (V (Fin g) ⧸ (matrixLinearDef_704 X).map (IsMatrixLinearNeZeroPred10 g)) ⊥ :=
  matrixLinearDef_746 X.absDef_314 X.ne_zero (matrix_linear_mem_lem_2386 X)

theorem matrix_linear_iff_lem_926 {a : V (Fin g)} : (SchemesCurvesNs32 X).map a = 0 ↔ a ∈ X.matrixMatrixDef_12 := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (matrixLinearDef_704 X).map (IsMatrixLinearNeZeroPred10 g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, PolynomialRingsNs1366.matrix_iff_lem_8]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, core_arithmetic_iff_lem_200 l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_522.1 (X.le hb)
    exact ⟨l, hb, (core_arithmetic_iff_lem_200 l).symm⟩

theorem matrix_linear_eq_lem_3682 (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem matrix_linear_eq_lem_1582 {G : V (Fin g) → ℂ} (h : (SchemesCurvesNs32 X).CoreArithmeticNs218 G) :
    MatrixLinearNs1424 X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [matrix_linear_eq_lem_3682]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := matrix_linear_eq_lem_756 h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [matrix_linear_eq_lem_12562, core_arithmetic_lt_lem_812, Nat.cast_smul_eq_nsmul, h.2 (linear_recurrence_eq_of_computable_lem l) ((matrix_linear_iff_lem_926 X).2 (PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨l, hl, rfl⟩))]

theorem matrix_linear_exists_lem_970 {F : V (Fin g) → ℂ} (hF : F ∈ submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (SchemesCurvesNs32 X).CoreArithmeticNs218 G ∧ F = fun x => G (16 • x) := by
  have hF' : MatrixLinearNs1424 X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (matrix_linear_eq_lem_3682 G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (matrix_linear_iff_lem_926 X).1 hl
  have e := hF'.2 b hb
  rw [matrix_linear_eq_lem_12562] at e
  have e' := matrix_linear_ne_zero_lem_342 (by norm_num) e
  rwa [core_arithmetic_lt_lem_812, Nat.cast_smul_eq_nsmul] at e'

end MatrixLinearNs1206

theorem matrix_linear_eq_lem_5830 : MatrixLinearNs1206 := by
  intro g k Γ X
  classical
  let Y := MatrixLinearNs1206.SchemesCurvesNs32 X
  let e := Fintype.equivFin (MatrixLinearNs1568 (Fin g) (16 * k))
  let h_step_hyp_31282 : Fin (Fintype.card (MatrixLinearNs1568 (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.matrix_linear_prop_lem_16 (e.symm i)
  have sub : Set.range Y.matrix_linear_prop_lem_16 ⊆ Set.range h_step_hyp_31282 := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [h_step_hyp_31282]⟩
  have sys : Y.SchemesCurvesNs554 h_step_hyp_31282 := ⟨fun i => CombinatoricsGraphNs30.core_arithmetic_eq_lem_11064 (X := Y) _,
    fun σ i => (CombinatoricsGraphNs30.core_arithmetic_eq_lem_11064 (X := Y) _).matrix_linear_eq_lem_2868 σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.matrix_linear_exists_lem_94
  refine ⟨_, fun i a => h_step_hyp_31282 i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (MatrixLinearNs1206.matrix_linear_iff_lem_926 X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact MatrixLinearNs1206.matrix_linear_eq_lem_1582 X (CombinatoricsGraphNs30.core_arithmetic_eq_lem_11064 (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := MatrixLinearNs1206.matrix_linear_exists_lem_970 X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (submodule_sum_ne_zero_lem _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (convex_measure_exists_lem_240 X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
