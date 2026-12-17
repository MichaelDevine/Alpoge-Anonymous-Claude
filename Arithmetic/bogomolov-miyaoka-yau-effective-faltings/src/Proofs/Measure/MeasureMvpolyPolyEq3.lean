import Proofs.Measure.MeasureComplexFilterIff

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem norm_log_eq_of_complex_lem_3 {u v : ℂ} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) :
    Real.log (‖u * v‖ ^ 2) = Real.log (‖u‖ ^ 2) + Real.log (‖v‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (by simpa using hu) (by simpa using aux_sym_6589)]

private theorem norm_log_eq_of_complex_lem_4 {X : Type} {F : Set X} {f : X → ℂ} (hF : F.Finite) (h : ∀ x ∈ F, f x ≠ 0) :
    Real.log (‖∏ᶠ x ∈ F, f x‖ ^ 2) = ∑ᶠ x ∈ F, Real.log (‖f x‖ ^ 2) := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hF, finsum_mem_eq_finite_toFinset_sum _ hF, norm_prod,
    ← Finset.prod_pow, Real.log_prod]
  intro x hx
  simpa using h x (hF.mem_toFinset.1 hx)

private theorem complex_norm_ne_zero_of_multiset_lem (s : Multiset ℂ) : ∃ a : ℂ →₀ ℝ, ∀ z, (s.map (z - ·)).prod ≠ 0 →
    Real.log (‖(s.map (z - ·)).prod‖ ^ 2) = a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons β s ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨Finsupp.single β 1 + a, fun z hz => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons] at hz ⊢
    rw [norm_log_eq_of_complex_lem_3 (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), ha z (right_ne_zero_of_mul hz),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul]

theorem complex_norm_ne_zero_of_poly_lem {Q : Polynomial ℂ} (hQ : Q ≠ 0) : ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ z, Q.eval z ≠ 0 →
    Real.log (‖Q.eval z‖ ^ 2) = c + a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  obtain ⟨a, ha⟩ := complex_norm_ne_zero_of_multiset_lem Q.roots
  refine ⟨a, Real.log (‖Q.leadingCoeff‖ ^ 2), fun z hz => ?_⟩
  rw [(IsAlgClosed.splits Q).eval_eq_prod_roots] at hz ⊢
  rw [norm_log_eq_of_complex_lem_3 (Polynomial.leadingCoeff_ne_zero.2 hQ) (right_ne_zero_of_mul hz),
    ha z (right_ne_zero_of_mul hz)]

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1}

theorem mvpoly_poly_ne_zero_lem_11 (sh : mvpolyComplexDerivDef_4) (aux_sym_1403 : mvpolyPolyComplexDef_9) (hC : C.mvpolyEvalDef_9) {f : X → ℂ}
    (hf : C.AuxNs3221 f) : ∃ (m : ℕ) (Q : Polynomial ℂ), ∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 →
      Q.eval z = MvPolynomial.eval (fun _ => z) C.Δ ^ m * ∏ᶠ x ∈ C.aux_sym_124 (fun _ => z), f x := by
  obtain ⟨a, P, hP⟩ := (aux_sym_1403 1 X C hC).2.2.2.1 f hf
  obtain ⟨Q, -, -, hQ⟩ := AuxNs329.poly_eval_lem (P.coeff 0)
  refine ⟨a * C.aux_sym_377, (-1) ^ C.aux_sym_377 * Q, fun z hz => ?_⟩
  have hfin := hC.2.2.2 fun _ => z
  have h := hP _ hz 0
  rw [Polynomial.eval₂_at_zero, hQ, finprod_mem_eq_finite_toFinset_prod _ hfin] at h
  simp only [zero_sub, ← neg_mul, Finset.prod_mul_distrib, Finset.prod_const] at h
  rw [← ncard_eq_toFinset_card _ hfin, (sh 1 X C hC).2.1 _ hz] at h
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, Polynomial.eval_mul, h, ← mul_assoc, pow_mul]
  simp [← mul_pow]

theorem complex_norm_eq_zero_of_mvpoly_lem (sh : mvpolyComplexDerivDef_4) (aux_sym_1403 : mvpolyPolyComplexDef_9) (hC : C.mvpolyEvalDef_9) {f : X → ℂ} (hf : C.AuxNs3221 f)
    {z₀ : ℂ} (hz₀ : MvPolynomial.eval (fun _ => z₀) C.Δ ≠ 0) (h₀ : ∀ x ∈ C.aux_sym_124 (fun _ => z₀), f x ≠ 0) :
    C.auxDef_8461 (fun x => Real.log (‖f x‖ ^ 2)) 0 ∧ {z : ℂ | ∃ x ∈ C.aux_sym_124 (fun _ => z), f x = 0}.Finite := by
  obtain ⟨m, Q, hQ⟩ := mvpoly_poly_ne_zero_lem_11 sh aux_sym_1403 hC hf
  obtain ⟨D, h_step_19176, -, hD⟩ := AuxNs329.poly_eval_lem C.Δ
  have aux_sym_8200 : ∀ z : ℂ, ∏ᶠ x ∈ C.aux_sym_124 (fun _ => z), f x ≠ 0 ↔ ∀ x ∈ C.aux_sym_124 (fun _ => z), f x ≠ 0 := fun z => by
    rw [finprod_mem_eq_finite_toFinset_prod _ (hC.2.2.2 _), Finset.prod_ne_zero_iff]
    simp only [Finite.mem_toFinset]
  have h_step_38679 : Q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero m hz₀) ((aux_sym_8200 z₀).2 h₀) ((hQ z₀ hz₀).symm.trans Polynomial.eval_zero)
  obtain ⟨a, c, ha⟩ := complex_norm_ne_zero_of_poly_lem h_step_38679
  obtain ⟨b, d, hb⟩ := complex_norm_ne_zero_of_poly_lem (h_step_19176 hC.1)
  have hroots : {z : ℂ | Q.eval z = 0}.Finite := Polynomial.finite_setOfPred_isRoot h_step_38679
  refine ⟨(complex_norm_iff_lem hC.1).2 ⟨a - (m : ℝ) • b, |c - m * d|, _,
    hroots.union (AuxNs329.mvpoly_eval_eq_zero_of_complex_lem hC.1), fun z hz => le_of_eq ?_⟩, hroots.subset ?_⟩
  · simp only [mem_union, mem_ofPred_eq, not_or] at hz
    have h₁ := hQ z hz.2
    have h₂ : ∏ᶠ x ∈ C.aux_sym_124 (fun _ => z), f x ≠ 0 := right_ne_zero_of_mul (h₁ ▸ hz.1)
    have h₃ := ha z hz.1
    have h₄ := hb z (hD z ▸ hz.2)
    rw [h₁, norm_log_eq_of_complex_lem_3 (pow_ne_zero m hz.2) h₂, norm_pow, ← pow_mul, mul_comm m, pow_mul, Real.log_pow, hD, h₄,
      norm_log_eq_of_complex_lem_4 (hC.2.2.2 _) ((aux_sym_8200 z).1 h₂)] at h₃
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _, Finsupp.sum_smul_index' fun _ => zero_mul _]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    congr 1
    linarith
  · rintro z ⟨x, hx, hfx⟩
    have hz : MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 := by
      have := hC.2.1 x hx.1
      rwa [show C.p x = fun _ => z from hx.2] at this
    by_contra h
    exact (aux_sym_8200 z).1 (right_ne_zero_of_mul fun e => h ((hQ z hz).trans e)) x hx hfx

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
