module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticDirectedNs
open CoreArithmeticNs170.Sub ConvexMeasureNs826 MatrixLinearNs254
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem combinatorics_graph_eq_lem_5736 (p : K × K) (α β : K) (e : ℕ) :
    matrixDef_770 p (e + 1) * matrixDef_328 α β e = (α * p.1 + β * p.2) • matrixDef_770 p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [core_arithmetic_eq_of_matrix_lem_266, matrixDef_770, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem combinatorics_graph_eq_lem_2438 (c : K) (p : K × K) (e : ℕ) : matrixDef_770 (c • p) e = c ^ (e - 1) • matrixDef_770 p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [matrixDef_770, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem combinatorics_graph_eq_lem_6244 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : tensorLiouvilleDef_10 (matrixDef_328 α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := matrix_eq_of_coprime_lem_2
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact core_arithmetic_eq_of_matrix_lem_10 hs

theorem polynomial_rings_ne_zero_lem_112 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem combinatorics_graph_eq_lem_3868 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    matrixLinearDef_900 A = matrixLinearDef_900 (M := M) (A.map (matrixDef_770 p (e + 1))) + matrixLinearDef_900 (M := M) (A.tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e)) :=
  matrix_linear_eq_of_matrix_lem_210 (combinatorics_graph_eq_lem_6244 (polynomial_rings_ne_zero_lem_112 hp) e) (matrix_linear_prop_lem_1500 hp e) A

theorem combinatorics_graph_le_lem_326 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.tensorLiouvilleDef_10 (matrixDef_328 α β e)).map (matrixDef_770 p e) ≤ A.map (matrixDef_770 p (e + 1)) := by
  rw [← matrix_linear_eq_of_matrix_lem_842 h.isUnit, ← combinatorics_graph_eq_lem_5736, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (matrix_le_lem_4 _ A)

theorem coeff_eq_lem_284 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (matrixDef_770 p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (matrix_le_lem_6 _ (matrix_iff_lem_18.1 (h α β e))).trans (combinatorics_graph_le_lem_326 hl _)

theorem combinatorics_graph_eventually_lem_40 {s s' : OnePoint K} (h : s' ≠ s) : (IsConvexMeasureExistsPred2 s).2 * (IsConvexMeasureExistsPred2 s').1 + -(IsConvexMeasureExistsPred2 s).1 * (IsConvexMeasureExistsPred2 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [IsConvexMeasureExistsPred2]
  · simp [IsConvexMeasureExistsPred2]
  · simpa [IsConvexMeasureExistsPred2, add_neg_eq_zero] using h

theorem combinatorics_graph_ne_zero_lem_120 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (IsConvexMeasureExistsPred2 s).1 + β * (IsConvexMeasureExistsPred2 s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := convex_measure_eq_zero_lem_962 (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (IsConvexMeasureExistsPred2 s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(IsConvexMeasureExistsPred2 s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (combinatorics_graph_eventually_lem_40 hs)

theorem CoreArithmeticDirectedNs2.combinatorics_graph_le_lem_1300 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.tensorLiouvilleDef_10 (matrixCoeffDef_6 q e (e + m))).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e) ≤ A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show matrixCoeffDef_6 (1 : K[X]) e (e + 0) = 1 from matrix_coeff_nat_deg_lt_lem e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, combinatorics_graph_ne_zero_lem_120 h₀] with s hs hl A
    rw [← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e + m) (by have := hq.nat_deg_abs_le_lem_2; omega), ← submodule_matrix_abs_lt_lem]
    refine (hs _).trans ?_
    have := combinatorics_graph_le_lem_326 hl (e := e + m) A
    rwa [matrix_coeff_eq_lem_4] at this

theorem coeff_mem_of_poly_card_lem (T : Finset (OnePoint K)) : ∃ q, CoreArithmeticDirectedNs2 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), matrixLinearDef_900 A ≤ ∑ s ∈ T, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e')) +
      matrixLinearDef_900 (M := M) (A.tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [matrix_coeff_nat_deg_lt_lem]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (polynomial_rings_ne_zero_lem_112 (convex_measure_ne_zero_lem_80 s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := combinatorics_graph_eq_lem_3868 (convex_measure_ne_zero_lem_80 s) (e := e + T.card) A
    have h₂ := ih e _ rfl (tensorLiouvilleDef_10 (matrixDef_328 (IsConvexMeasureExistsPred2 s).2 (-(IsConvexMeasureExistsPred2 s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      core_arithmetic_le_lem_1328 (combinatorics_graph_le_lem_326 (combinatorics_graph_eventually_lem_40 (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ (by have := hq.nat_deg_abs_le_lem_2; omega), ← matrix_coeff_eq_lem_4] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem card_sum_eq_zero_lem_2 (A : M.Sub (Fin 0)) : matrixLinearDef_900 A = 0 := by rw [matrix_linear_eq_lem_11300 A ⊥, convex_measure_eq_zero_lem_754]

theorem sum_le_lem_676 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    matrixLinearDef_900 A ≤ ∑ s ∈ T, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) T.card)) := by
  obtain ⟨q, -, h⟩ := coeff_mem_of_poly_card_lem (M := M) T
  simpa only [card_sum_eq_zero_lem_2, add_zero] using h 0 _ (zero_add _).symm A

theorem combinatorics_graph_prop_lem_612 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) : matrixLinearDef_900 A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (sum_le_lem_676 T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem combinatorics_graph_prop_lem_562 [Infinite K] {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {ρ : ℝ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) (e : ℕ) : matrixLinearDef_900 (a.IsMatrixProdNeZeroPred e) ≤ e * ρ := by
  rw [core_arithmetic_eq_lem_14254]
  refine core_arithmetic_le_lem_4022 (core_arithmetic_le_lem_5522 h e) fun x => combinatorics_graph_prop_lem_612 ?_
  filter_upwards [x.2.combinatorics_graph_le_lem_1300 (M := M) e] with s hs
  exact (core_arithmetic_le_lem_1328 (hs _)).trans (matrix_linear_eq_of_mvpoly_poly_lem_12 s _)

theorem tendsto_prop_of_sum_lem {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem combinatorics_graph_prop_lem_1154 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {ρ C : ℝ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ matrixLinearDef_900 (a e)) :
    Tendsto (fun s => matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_prop_of_sum_lem (f := fun s => ρ - matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) (c := C)
    (fun s => sub_nonneg.2 (core_arithmetic_le_lem_4022 (coeff_eq_lem_284 h (convex_measure_ne_zero_lem_80 s)).directed_le (matrix_linear_eq_of_mvpoly_poly_lem_12 s))) fun T => by
      have h₁ := (hlg _).trans (sum_le_lem_676 T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        core_arithmetic_le_lem_1328 (le_iSup (α := M.Sub Unit) (fun e => (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end CoreArithmeticDirectedNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
