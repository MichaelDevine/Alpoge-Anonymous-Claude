import Proofs.WittSubspace.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspaceNs18
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4 TensorRestricts ExpSumStruct ConvexMeasureStruct102 ExpAbsStruct2 ConvexMeasureStruct110)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CombinatoricsGraphNs1022

variable {𝒜 : Type}

def combinatoricsGraphDef_106 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) (t : Finset 𝒜) : 𝒜 → convexMeasureDef_52 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem combinatorics_graph_eq_lem_1448 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) : combinatoricsGraphDef_106 f Z ∅ = Z := by
  funext α ω
  simp [combinatoricsGraphDef_106]

theorem combinatorics_graph_eq_lem_5344 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → convexMeasureDef_52) :
    combinatoricsGraphDef_106 f Z Finset.univ = matrix_linear_exists_lem_20 (fun v => v + f v) Z := by
  funext α ω
  simp [combinatoricsGraphDef_106, matrix_linear_exists_lem_20]

theorem combinatorics_graph_eq_lem_5202 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → convexMeasureDef_52) (t : Finset 𝒜) (ω : towerBound) {β : 𝒜} (hβ : β ∉ s) : combinatoricsGraphDef_106 f Z t β ω = Z β ω := by
  simp [combinatoricsGraphDef_106, core_arithmetic_eq_zero_lem_46 _ β hβ]

theorem combinatorics_graph_eq_lem_5062 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → convexMeasureDef_52) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    combinatoricsGraphDef_106 f Z (insert a t) = Function.update (combinatoricsGraphDef_106 f Z t) a
      (fun ω => combinatoricsGraphDef_106 f Z t a ω + f (fun β => combinatoricsGraphDef_106 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => combinatoricsGraphDef_106 f Z t β ω) a = f (fun β => Z β ω) a :=
    matrix_eq_lem_1888 a fun β hβ => combinatorics_graph_eq_lem_5202 core_arithmetic_eq_zero_lem_46 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [combinatoricsGraphDef_106, ha]
  · simp [combinatoricsGraphDef_106, h]

theorem combinatorics_graph_eq_lem_5194 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (matrix_eq_lem_1888 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [core_arithmetic_eq_zero_lem_46 v a ha, core_arithmetic_eq_zero_lem_46 w a ha]

theorem exp_card_prop_of_abs_lem [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : ExpAbsStruct2) {Z : 𝒜 → convexMeasureDef_52} {z : 𝒜 → ℝ} {x : ℝ}
    (IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (matrix_eq_lem_1888 : ∀ α, DependsOn (fun v => f v α) sᶜ) (core_arithmetic_eq_zero_lem_46 : ∀ v, ∀ α ∉ s, f v α = 0)
    (prod_prop_lem : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : ConvexMeasureNs2086 (combinatoricsGraphDef_106 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [combinatorics_graph_eq_lem_1448] using IsConvexMeasureExistsPred82
  | insert a t ha ih =>
    have h := hAdd (combinatoricsGraphDef_106 f Z t) z _ ih a (fun v => f v a)
      (combinatorics_graph_eq_lem_5194 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 a) (Real.exp (z a - x)) fun v core_arithmetic_eq_lem_15176 => prod_prop_lem v core_arithmetic_eq_lem_15176 a
    rw [← combinatorics_graph_eq_lem_5062 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem exp_le_of_log_prime_lem {p : ℕ} (hp : 0 < p) {artinGaloisDef_1300 : ℝ} (h : Real.log p ≤ artinGaloisDef_1300) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * artinGaloisDef_1300) := by
  have h1 : (p : ℝ) ≤ Real.exp artinGaloisDef_1300 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem exp_card_le_of_sum_lem [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CombinatoricsGraphNs1022

open CombinatoricsGraphNs1022 in
theorem combinatorics_graph_eq_lem_1842 : IsCoreArithmeticEqPred1906 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_step_hyp_13192, h_has_deriv_hyp_6, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_step_hyp_12008⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  intro 𝒜 _ _ Z z x IsConvexMeasureExistsPred82
  refine ⟨fun {A} {n} S hx => ?_, fun s f matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 prod_prop_lem => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_step_hyp_13192 Z z 0 IsConvexMeasureExistsPred82 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : TensorRestricts Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.artinGaloisDef_1300 - x)) := by
      unfold TensorRestricts at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact exp_card_le_of_sum_lem hx (exp_le_of_log_prime_lem hp (S.hP P hP).2 n)
    exact h_has_deriv_hyp_6 _ Z _ IsConvexMeasureExistsPred82.1 hR'
  · obtain ⟨g, hg⟩ := h_step_hyp_12008 Z _ z 0 _ IsConvexMeasureExistsPred82 (exp_card_prop_of_abs_lem hAdd IsConvexMeasureExistsPred82 matrix_eq_lem_1888 core_arithmetic_eq_zero_lem_46 prod_prop_lem Finset.univ)
    refine ⟨g, ?_⟩
    rw [combinatorics_graph_eq_lem_5344] at hg
    unfold MatrixLinearNs2764 at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (schemes_curves_eq_lem_2)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace ConvexMeasureNs428

private theorem exp_le_lem_390 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem exp_abs_eq_zero_lem_2 (z₁ : ℝ) :
    (expDef_50 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [expDef_50, ncard_eq_lem_20 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem abs_le_lem_150 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have abelianHeightsDef_526 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submodule_mem_lem_106 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast abelianHeightsDef_526
  have h_eq_hyp_404 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submodule_mem_lem_106]; linarith

theorem log_exp_le_lem_104 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    absMeasurableDef (((expDef_50 z₁).prod (expDef_50 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (expDef_50 z) ≤
      8 * Real.exp (-x) := by
  set p := expDef_50 (z - Real.log u)
  set q := expDef_50 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_mem_hyp_98 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := exp_le_lem_536 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_coeff_eq_hyp_48
  set matrix_linear_exists_lem_470 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set IsCoreArithmeticLtPred24 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = IsCoreArithmeticLtPred24 ∘ matrix_linear_exists_lem_470 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_coeff_eq_hyp_48]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)).map IsCoreArithmeticLtPred24 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_mem_hyp_98]
    exact Real.exp_le_exp.2 (by linarith)
  have val_fld_2826 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_le_lem_390 h₂
  have val_fld_1674 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_mem_hyp_98]
    exact exp_le_lem_390 h₁
  have val_fld_2138 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans val_fld_2826
  have matrix_linear_eq_lem_5150 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_mem_hyp_98]
  have hA : absMeasurableDef ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := convex_measure_le_lem_4314 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v core_arithmetic_eq_lem_15176 => ?_
    · rw [hq, exp_abs_eq_zero_lem_2, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at core_arithmetic_eq_lem_15176
      refine (exp_abs_le_lem_48 _ _).trans ?_
      rw [matrix_linear_eq_lem_5150, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := abs_le_lem_150 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_eq_hyp_7902 : (p.prod q).map matrix_linear_exists_lem_470 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      absMeasurableDef ((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_eq_hyp_7902]
    exact (discr_measurable_le_lem _ _ matrix_linear_exists_lem_470).trans hA
  have := convex_measure_eq_lem_3416 z hu1
  have hC : absMeasurableDef (p.prod (q.map fun y => y % (u : ℤ))) (IsLogLePred2 z u) ≤ 2 * Real.exp (-x) := by
    refine (convex_measure_le_lem_218 _ _ _ _).trans ?_
    rw [abs_eq_zero_lem_432, zero_add]
    refine (exp_le_lem_552 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : absMeasurableDef ((IsLogLePred2 z u).map IsCoreArithmeticLtPred24) (expDef_50 z) ≤ 2 * Real.exp (-x) := by
    refine (exp_le_lem_642 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (discr_measurable_le_lem _ _ IsCoreArithmeticLtPred24).trans ((convex_measure_le_lem_2026 _ _ _).trans (add_le_add hB hC))
  have := convex_measure_le_lem_2026 (((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)).map IsCoreArithmeticLtPred24) ((IsLogLePred2 z u).map IsCoreArithmeticLtPred24) (expDef_50 z)
  linarith

theorem log_eq_lem_112 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((expDef_50 (z₁ α)).prod (expDef_50 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => expDef_50 (z₁ α)).prod
        (Measure.pi fun α => expDef_50 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_4532]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => expDef_50 (z₁ α))
    (fun α => expDef_50 (z α - Real.log u))).map_eq
  have matrix_linear_eq_lem_9940 := Measure.pi_map_pi (μ := fun α => (expDef_50 (z₁ α)).prod (expDef_50 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← matrix_linear_eq_lem_9940]
  rfl

end ConvexMeasureNs428

open ConvexMeasureNs428 in
theorem convex_measure_eq_lem_1204 : IsCoreArithmeticEqPred1944 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) := by
    unfold schemes_curves_eq_lem_2
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).mvpoly_poly_eq_lem_28 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_step_hyp_28838 : schemes_curves_eq_lem_2 (matrix_linear_exists_lem_20 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (schemes_curves_eq_lem_2 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold schemes_curves_eq_lem_2
    rw [Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem hc.1)]
    rfl
  have h0 := (discr_measurable_le_lem _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (sum_le_lem_1118 _ (fun α => expDef_50 (z α))).trans
    (Finset.sum_le_sum fun α _ => log_exp_le_lem_104 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← log_eq_lem_112] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_step_hyp_28838]
  have h2 := convex_measure_le_lem_2026 ((schemes_curves_eq_lem_2 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => expDef_50 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 IsZmodZmodExistsPred4)

namespace CombinatoricsGraphNs726

variable {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n)

theorem combinatorics_graph_le_lem_294 : 0 ≤ S.coreArithmeticDef_2634 := by
  have := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  unfold CoreArithmeticNs106.coreArithmeticDef_2634
  positivity

theorem witt_subspace_prop_lem_980 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.CoreArithmeticInjNs2}
    (hP : P ∈ S.W) (Z : 𝒜 → convexMeasureDef_52) {w : σ → 𝒜 → A.CoreArithmeticNs16} (hw : ConvexMeasureNs2250 P w) (p : ℝ) :
    S.AbelianHeightsLogDerivNs P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have matrix_linear_exists_lem_288 : S.IsConvexMeasureExistsPred2 w 0 P E = 0 := by
    have h := (S.cont P hP).IsAbsExistsPred204.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_step_hyp_26672 : A.primeDef_126 P 0 = 0 := by
    have h := A.convex_measure_eq_lem_6320 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [matrix_linear_exists_lem_288, h_step_hyp_26672, dist_self]

end CombinatoricsGraphNs726

open CombinatoricsGraphNs726 in
theorem combinatorics_graph_eq_lem_2272 : IsCoreArithmeticEqPred570 := by
  intro h_step_hyp_55342 h_le_hyp_5486 _ h_step_hyp_24776 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD h_step_hyp_58940
  classical
  have hK := h_step_hyp_55342 S
  have h_abs_hyp_36 : ∀ i, 0 ≤ D i + S.coreArithmeticDef_2634 := fun i =>
    add_nonneg ((A.convex_measure_eq_zero_lem_348 (hy i).1).trans (hy i).2.2) (combinatorics_graph_le_lem_294 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.coreArithmeticDef_2634) ≤ S.AbelianHeightsNs490 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_abs_hyp_36 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.ConvexMeasureNs4 (s.card * R) (∑ i ∈ s, (D i + S.coreArithmeticDef_2634)) x ∧
      S.ConvexMeasureNs2124 (m + s.card * S.coreArithmeticDef_1400) fun P => (ConvexMeasureNs2250 P w ∧ ∀ i, S.AbelianHeightsLogDerivNs P Z w (a i) (y i) (e i) p) ∧
        S.AbelianHeightsLogDerivNs P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.mvpoly_poly_eq_lem_4)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨ConvexMeasureReductionNs.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, by simp [A.witt_subspace_eq_lem_1384]⟩, ?_⟩
      refine hK.mono h_step_hyp_58940 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using witt_subspace_prop_lem_980 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivDef_58⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.CombinatoricsGraphNs470 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_step_hyp_28136 : S.AbelianHeightsNs112 x := ⟨fx, lx.mono hcard, derivDef_58.trans (hsub s)⟩
      have matrix_linear_le_lem_796 : R ≤ S.CombinatoricsGraphNs470 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_step_hyp_3082 : S.AbelianHeightsNs112 (y j) := ⟨(hy j).1, (hy j).2.1.mono matrix_linear_le_lem_796,
        (hy j).2.2.trans ((le_add_of_nonneg_right (combinatorics_graph_le_lem_294 S)).trans
          ((Finset.single_le_sum (fun i _ => h_abs_hyp_36 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_step_hyp_21284, -, matrix_linear_mem_lem_1702⟩ := h_le_hyp_5486 S x (y j) h_step_hyp_28136 h_step_hyp_3082
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx matrix_linear_mem_lem_1702) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_step_hyp_24776 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.mvpoly_poly_eq_lem_4 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem combinatorics_graph_le_of_abs_lem_22 (hF : WittSubspaceNs340) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : logHeightFinrankDef_2 (s - (N : 𝓞 F)) ≤ logHeightFinrankDef_2 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, matrix_linear_le_lem_250, -⟩ := hF s (-(N : 𝓞 F))
  have h_le_hyp_11796 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have matrix_linear_eq_lem_5150 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_le_hyp_11796.trans matrix_linear_eq_lem_5150)
  rw [sub_eq_add_neg]
  linarith

private theorem combinatorics_graph_eq_of_abs_zmod_lem {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem combinatorics_graph_eq_lem_3992 : IsCoreArithmeticEqPred982 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_step_hyp_26672⟩ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.red C
  have h_le_hyp_14672 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : IsPadicValLogPrimeLePred g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_le_hyp_14672)⟩
  have m1 := L.prop_fld_698 hfg hg' S.val_fld_6058
  have diff_on_diff_exists_lem_8 : ∀ v, logNorm (s - (N v : A.CoreArithmeticNs16)) ≤ T := fun v =>
    (hF (s - (N v : A.CoreArithmeticNs16)) 0).2.1.trans ((combinatorics_graph_le_of_abs_lem_22 hF s (C.le v)).trans hT)
  have log_sum_prod_exists_lem := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.CoreArithmeticNs16))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (diff_on_diff_exists_lem_8 v)
  have abelian_heights_eq_lem_2914 : S.ConvexMeasureNs2124 0 fun P : A.CoreArithmeticInjNs2 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (combinatorics_graph_eq_of_abs_zmod_lem (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and abelian_heights_eq_lem_2914 log_sum_prod_exists_lem) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_step_hyp_26672 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

end

end
