module
public import Proofs.CombinatoricsGraph.CurvesLogLe1542

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem core_arithmetic_eq_lem_17554 (hV : SchemesCurvesNs258) (O : points_2 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_2 O (x + y) = value_2 O x + value_2 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_2 O (x * y) = value_2 O x * value_2 O y) ∧
    ∀ c : F, value_2 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem mvpoly_poly_supp_exists_lem_4 (hV : SchemesCurvesNs258) (O : points_2 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_2 O (aeval t p) = p.eval (value_2 O t) := by
  obtain ⟨matrix_linear_le_lem_250, hmul, hc⟩ := core_arithmetic_eq_lem_17554 hV O
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ value_2 O (t ^ n) = value_2 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, matrix_linear_le_lem_250 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (deriv_coeff_nat_deg_le_lem_6 n).1, by rw [hmul _ ha _ (deriv_coeff_nat_deg_le_lem_6 n).1, hc, (deriv_coeff_nat_deg_le_lem_6 n).2]⟩

private theorem sum_eq_lem_2572 (hV : SchemesCurvesNs258) (O : points_2 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_2 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_2 O (f i) := by
  classical
  obtain ⟨matrix_linear_le_lem_250, -, hc⟩ := core_arithmetic_eq_lem_17554 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [matrix_linear_le_lem_250 _ (hf a) _ ih.1, ih.2]⟩

private theorem sum_eq_lem_2648 (hV : SchemesCurvesNs258) (𝓑 : CombinatoricsGraphNs10 F K) (O : points_2 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_sum_hyp_218 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    value_2 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (derivAbsSumDef 𝓑.m 𝓑.table l k a).eval (value_2 O 𝓑.t) * value_2 O (𝓑.ω a)) /
        (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := core_arithmetic_eq_lem_17554 hV O
  have h_step_hyp_28920 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_sum_hyp_218 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, h_le_hyp_8316⟩ := mvpoly_poly_supp_exists_lem_4 hV O ht (matrixDetDef_80 𝓑.m 𝓑.table)
  have h_mem_hyp_3054 : ∀ n : ℕ, aeval 𝓑.t (matrixDetDef_80 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      value_2 O (aeval 𝓑.t (matrixDetDef_80 𝓑.m 𝓑.table) ^ n) =
        (matrixDetDef_80 𝓑.m 𝓑.table).eval (value_2 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := mvpoly_poly_supp_exists_lem_4 hV O ht (matrixDetDef_80 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_abs_hyp_36 : ∀ a, aeval 𝓑.t (derivAbsSumDef 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (mvpoly_poly_supp_exists_lem_4 hV O ht _).1 (hω a)
  have h := congrArg (value_2 O) (sum_eq_lem_900 𝓑 l k)
  rw [hmul _ (h_mem_hyp_3054 (k + 1)).1 _ (h_step_hyp_28920 k), (h_mem_hyp_3054 (k + 1)).2,
    (sum_eq_lem_2572 hV O Finset.univ _ h_abs_hyp_36).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (mvpoly_poly_supp_exists_lem_4 hV O ht _).1 _ (hω a), (mvpoly_poly_supp_exists_lem_4 hV O ht _).2]

end Values

theorem core_arithmetic_eq_lem_4736 : IsCoreArithmeticEqPred1210 := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨prop_fld_2140, hdisc, h_step_hyp_30842⟩ := hP
  obtain ⟨h_mem_hyp_2992, h_step_hyp_11214⟩ := h_step_hyp_30842 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (value_2 O (𝓑.ω a)) ≤ H := fun a =>
    h_step_hyp_30842 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_sum_hyp_218 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_step_hyp_30842 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (log_height_le_lem_88 _).trans h_step_hyp_11214
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.nat_deg_ne_zero_fld l l' a h
      have := hS.card_le_lem_162 l
      have := hS.card_le_lem_162 l'
      omega
  rw [sum_eq_lem_2648 hV 𝓑 O prop_fld_2140 h_mem_hyp_2992 (fun a => (hω a).1) h_sum_hyp_218 hdisc l k]
  refine (sum_le_of_coeff_nat_deg_lem hL.1 𝓑.m 𝓑.table g H (value_2 O 𝓑.t)
    (fun a => value_2 O (𝓑.ω a)) hm hd hS.table h_step_hyp_11214 (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end Corollaries.Curves
