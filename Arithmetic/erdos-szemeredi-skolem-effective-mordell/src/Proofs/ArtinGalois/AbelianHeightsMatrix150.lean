module
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
public import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
public import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero
public import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology CombinatoricsGraphAnalyticNs4

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {hM : 0 < M} {b : CoreArithmeticNs3768 g M}

private abbrev matrixDef_150 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z : Fin g → ℂ) : CoreArithmeticNs3768 g M → ℂ :=
  fun c => matrixDef_362 M τ z c / matrixDef_362 M τ z b

private def mvpolyPolyDef_158 (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (b c : CoreArithmeticNs3768 g M) : mvpolyPolyDef_1234 hM ρ b :=
  ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def mvpolyPolyDef_1014 (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (b : CoreArithmeticNs3768 g M) (Q : MvPolynomial (CoreArithmeticNs3768 g M) L) : mvpolyPolyDef_1234 hM ρ b :=
  aeval (mvpolyPolyDef_158 hM ρ b) Q

private theorem artin_galois_ne_zero_lem_88 (hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
  have h1 : ((IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem artin_galois_eq_lem_4850 (hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0) (c : CoreArithmeticNs3768 g M) :
    ((IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (artin_galois_ne_zero_lem_88 hb).2
  change (ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) / (ρ (X b) / ρ (X (IsMatrixLinearLtPred38 hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem artin_galois_eventually_lem_90 (hS : MatrixLinearNs708 i τ ρ) (hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0)
    (c : CoreArithmeticNs3768 g M) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b) z =
      matrixDef_362 M τ z c / matrixDef_362 M τ z b := by
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS (artin_galois_ne_zero_lem_88 hb).1 (artin_galois_eq_lem_4850 hb c)]
    with z hz
  change mvpolyPolyDef_244 i τ ρ
    ((IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b : mvpolyPolyDef_804 hM ρ) : F) z = _
  rw [hz.2]
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88]

private theorem artin_galois_eventually_of_mvpoly_poly_lem_2 (hS : MatrixLinearNs708 i τ ρ) (hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0)
    (Q : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    ∀ᶠ z in combinatoricsGraphDef_524 g,
      matrixDef_862 i τ ((mvpolyPolyDef_1014 hM ρ b Q : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) z =
        eval (matrixDef_150 M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS a] with z hz
    simpa [mvpolyPolyDef_1014] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, combinatorics_graph_eventually_lem_2 hS (mvpolyPolyDef_1014 hM ρ b p : mvpolyPolyDef_804 hM ρ)
      (mvpolyPolyDef_1014 hM ρ b q)] with z h1 h2 h3
    have : ((mvpolyPolyDef_1014 hM ρ b (p + q) : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) =
        (mvpolyPolyDef_1014 hM ρ b p : mvpolyPolyDef_804 hM ρ) + mvpolyPolyDef_1014 hM ρ b q := by
      simp [mvpolyPolyDef_1014]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, artin_galois_eventually_lem_90 hS hb c,
      combinatorics_graph_eventually_lem_18 hS (mvpolyPolyDef_1014 hM ρ b p : mvpolyPolyDef_804 hM ρ)
        (IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b)] with z h1 h2 h3
    have : ((mvpolyPolyDef_1014 hM ρ b (p * X c) : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) =
        (mvpolyPolyDef_1014 hM ρ b p : mvpolyPolyDef_804 hM ρ) *
          (IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b) := by
      simp [mvpolyPolyDef_1014, mvpolyPolyDef_158]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem artin_galois_eq_of_mvpoly_poly_lem_304 (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (h_mvpoly_poly_hyp_50 : ∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a)
    (h_step_hyp_18436 : ∀ c, φ (mvpolyPolyDef_158 hM ρ b c) = matrixDef_362 M τ z₀ c / matrixDef_362 M τ z₀ b)
    (Q : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    φ (mvpolyPolyDef_1014 hM ρ b Q) = eval (matrixDef_150 M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_1014, h_mvpoly_poly_hyp_50]
  | add p q hp hq => simp only [mvpolyPolyDef_1014, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [mvpolyPolyDef_1014, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, h_step_hyp_18436]

private theorem mvpoly_poly_ne_zero_lem_242 (hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0) (r : mvpolyPolyDef_804 hM ρ) :
    ∃ Qs MatrixLinearNs972 : MvPolynomial (CoreArithmeticNs3768 g M) L,
      ((mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) ≠ 0 ∧
      r * (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_1234 hM ρ b) = mvpolyPolyDef_1014 hM ρ b Qs := by
  have h0 := (artin_galois_ne_zero_lem_88 hb).2
  have matrix_linear_le_lem_796 : IsDiffMatrixMatrixEventuallyPred hM ρ (IsMatrixLinearLtPred38 hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs MatrixLinearNs972 : MvPolynomial (CoreArithmeticNs3768 g M) L,
      ((mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ) * (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_1234 hM ρ b) =
        mvpolyPolyDef_1014 hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (IsMatrixLinearLtPred38 hM), ?_, ?_⟩
    · simp only [mvpolyPolyDef_1014, aeval_X, mvpolyPolyDef_158, matrix_linear_le_lem_796]
      exact div_ne_zero one_ne_zero hb
    · simp only [mvpolyPolyDef_1014, aeval_X, mvpolyPolyDef_158, matrix_linear_le_lem_796]
      change IsDiffMatrixMatrixEventuallyPred hM ρ c * (1 / IsDiffMatrixMatrixEventuallyPred hM ρ b) = IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [mvpolyPolyDef_1014], ?_⟩
    simp only [mvpolyPolyDef_1014, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [mvpolyPolyDef_1014, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [mvpolyPolyDef_1014, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (mvpolyPolyDef_158 hM ρ b) t₂) : mvpolyPolyDef_804 hM ρ) * h₁ +
        (↑(aeval (mvpolyPolyDef_158 hM ρ b) t₁) : mvpolyPolyDef_804 hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((mvpolyPolyDef_1014 hM ρ b s₁ : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) = 0
    · refine ⟨0, 1, by simp [mvpolyPolyDef_1014], ?_⟩
      have hx0 : (⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, mvpolyPolyDef_1014, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [mvpolyPolyDef_1014, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [mvpolyPolyDef_1014, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : mvpolyPolyDef_804 hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : mvpolyPolyDef_804 hM ρ) *
          (↑(aeval (mvpolyPolyDef_158 hM ρ b) t₂) : mvpolyPolyDef_804 hM ρ)) * h₁ +
        (↑(aeval (mvpolyPolyDef_158 hM ρ b) s₁) : mvpolyPolyDef_804 hM ρ) * h₂

private theorem artin_galois_prop_of_sum_lem_44 (hS : MatrixLinearNs708 i τ ρ)
    (h_step_hyp_26658 : ∀ (n : ℕ) (r : Fin n → mvpolyPolyDef_804 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ)
    (hAlg : ∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
      ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : mvpolyPolyDef_804 hM ρ)) : F) z = φ k)
    (s t : mvpolyPolyDef_1234 hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → mvpolyPolyDef_1234 hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        matrixDef_862 i τ ((s * x j - t * y j : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : mvpolyPolyDef_1234 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz coeff_ne_zero_of_val_lem
    set w : Fin (n + 1) → mvpolyPolyDef_1234 hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at coeff_ne_zero_of_val_lem
    obtain ⟨e, he, h_step_hyp_11710, hsum⟩ := h_step_hyp_26658 (n + 1) (fun k => (w k : mvpolyPolyDef_804 hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h_step_hyp_11710
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → mvpolyPolyDef_1234 hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) = 0 := by
      have : ((∑ k, a k * w k : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) =
          (∑ k, e k * (w k : mvpolyPolyDef_804 hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * matrixDef_862 i τ (w k : mvpolyPolyDef_804 hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (0 : mvpolyPolyDef_804 hM ρ) z = 0 := by
        filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [combinatorics_graph_prop_lem_462 (sum_eventually_lem_12 hS Finset.univ
          (fun k => (a k : mvpolyPolyDef_804 hM ρ) * (w k : mvpolyPolyDef_804 hM ρ))),
        combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          combinatorics_graph_eventually_lem_18 hS (a k : mvpolyPolyDef_804 hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), combinatorics_graph_prop_lem_462 h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : mvpolyPolyDef_804 hM ρ) * (w k : mvpolyPolyDef_804 hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show matrixDef_862 i τ (a k : mvpolyPolyDef_804 hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply coeff_ne_zero_of_val_lem
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem artin_galois_prop_of_sum_lem_26 (hS : MatrixLinearNs708 i τ ρ)
    (h_step_hyp_26658 : ∀ (n : ℕ) (r : Fin n → mvpolyPolyDef_804 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ)
    (hAlg : ∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
      ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : mvpolyPolyDef_804 hM ρ)) : F) z = φ k)
    (s t : mvpolyPolyDef_1234 hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → mvpolyPolyDef_1234 hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        matrixDef_862 i τ ((s * x j - t * y j : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) z = 0)
    (coeff_ne_zero_of_val_lem : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : mvpolyPolyDef_1234 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine artin_galois_prop_of_sum_lem_44 hS h_step_hyp_26658 φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      matrixDef_862 i τ ((s * x j - t * y j : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_104 {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem artin_galois_eq_of_mvpoly_poly_lem_192 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : CoreArithmeticNs3768 g M) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) (w : matrixDef_746 M τ b) :
    aeval (matrixDef_276 M τ b) P w = eval (matrixDef_150 M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, matrixDef_276, matrixDef_150]

theorem artin_galois_eq_lem_7220 : IsMatrixExistsPred46 := by
  intro hAn h_step_hyp_26658 hDiv g
  obtain ⟨M₁, hM₁, h_step_hyp_26658⟩ := h_step_hyp_26658 g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ h_mvpoly_poly_hyp_50 hAlg hz₀ h_step_hyp_18436 r hr
  obtain ⟨H, U, hU, h_mem_hyp_3050, h_step_hyp_15844, hae⟩ := hr
  have h_step_hyp_33310 := h_step_hyp_26658 M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => matrixDef_362 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : MatrixLinearNs708 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => complex_analytic_eq_lem_360 hAn convex_measure_eq_lem_4448 g M τ hτ L i Q hQ⟩
  have h_step_hyp_12776 : ∀ c, φ (mvpolyPolyDef_158 hM ρ b c) =
      matrixDef_362 M τ z₀ c / matrixDef_362 M τ z₀ b := h_step_hyp_18436
  have hb : IsDiffMatrixMatrixEventuallyPred hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_step_hyp_12776 b
    have h2 : mvpolyPolyDef_158 hM ρ b b = 0 := Subtype.ext (by simp [mvpolyPolyDef_158, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, MatrixLinearNs972, h_step_hyp_45786, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := mvpoly_poly_ne_zero_lem_242 hb r
  set Ps := map i Qs
  set ArtinGaloisNs1088 := map i MatrixLinearNs972
  set V := U ∩ {z | matrixDef_362 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      ContinuousOn (fun z => eval (matrixDef_150 M τ b z) P)
        {z | matrixDef_362 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have h_zmod_eq_hyp_14 : Set.EqOn (fun z => eval (matrixDef_150 M τ b z) Ps)
      (fun z => eval (matrixDef_150 M τ b z) ArtinGaloisNs1088 * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont ArtinGaloisNs1088).mono Set.inter_subset_right).mul
        (h_step_hyp_15844.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), matrixDef_862 i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (combinatorics_graph_prop_lem_462 (artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb Qs)),
      ae_restrict_of_ae (combinatorics_graph_prop_lem_462 (artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb MatrixLinearNs972)),
      ae_restrict_of_ae (combinatorics_graph_prop_lem_462 (combinatorics_graph_eventually_lem_18 hS r
        (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← log_height_finrank_eq_zero_of_mvpoly_poly_lem, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (matrixDef_276 M τ b) P ∈ matrixDef_570 M τ b := fun P => by
    rw [matrixDef_570, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem ArtinGaloisNs1088⟩ ⟨H, h_step_hyp_15844 z₀ h_mem_hyp_3050, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : matrixDef_746 M τ b) ∈ Subtype.val ⁻¹' U from h_mem_hyp_3050)] with w hw
    rw [artin_galois_eq_of_mvpoly_poly_lem_192, artin_galois_eq_of_mvpoly_poly_lem_192]
    exact h_zmod_eq_hyp_14 ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : matrixDef_570 M τ b, ∃ P,
      (u : matrixDef_746 M τ b → ℂ) = aeval (matrixDef_276 M τ b) P := fun u => by
    have : (u : matrixDef_746 M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (matrixDef_276 M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨MatrixLinearNs746, h_val_hyp_196⟩ := hsurj u
  obtain ⟨CoreArithmeticNs4006, h_step_hyp_25710⟩ := hsurj v
  have h_eq_hyp_9734 : ∀ z, matrixDef_362 M τ z b ≠ 0 →
      eval (matrixDef_150 M τ b z) Ps * eval (matrixDef_150 M τ b z) MatrixLinearNs746 =
        eval (matrixDef_150 M τ b z) ArtinGaloisNs1088 * eval (matrixDef_150 M τ b z) CoreArithmeticNs4006 := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, h_val_hyp_196, h_step_hyp_25710] at this
    change aeval (matrixDef_276 M τ b) Ps _ * _ = aeval (matrixDef_276 M τ b) ArtinGaloisNs1088 _ * _
      at this
    simpa only [artin_galois_eq_of_mvpoly_poly_lem_192] using this
  have h_ne_zero_hyp_1544 : eval (matrixDef_150 M τ b z₀) MatrixLinearNs746 ≠ 0 := by
    have := hu0
    rw [h_val_hyp_196, artin_galois_eq_of_mvpoly_poly_lem_192] at this
    exact this
  set ι := MatrixLinearNs746.support ⊕ CoreArithmeticNs4006.support
  set c : ι → ℂ := Sum.elim (fun d => MatrixLinearNs746.coeff d) (fun d => CoreArithmeticNs4006.coeff d)
  set h_mvpoly_poly_eq_hyp_28 : ι → MvPolynomial (CoreArithmeticNs3768 g M) L :=
    Sum.elim (fun d => monomial (d : CoreArithmeticNs3768 g M →₀ ℕ) 1) (fun _ => 0)
  set h_mvpoly_poly_hyp_6 : ι → MvPolynomial (CoreArithmeticNs3768 g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : CoreArithmeticNs3768 g M →₀ ℕ) 1)
  have h_step_hyp_32730 : ∀ᵐ z, matrixDef_362 M τ z b ≠ 0 := by
    have := convex_measure_eq_lem_4448 g (fun z => matrixDef_362 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (artin_galois_prop_of_sum_lem_26 hS h_step_hyp_33310 φ hAlg (mvpolyPolyDef_1014 hM ρ b Qs)
    (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972) c (fun k => mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k))
    (fun k => mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [h_step_hyp_32730, combinatorics_graph_prop_lem_462 (artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb Qs),
      combinatorics_graph_prop_lem_462 (artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb MatrixLinearNs972),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb (h_mvpoly_poly_eq_hyp_28 k)),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        artin_galois_eventually_of_mvpoly_poly_lem_2 hS hb (h_mvpoly_poly_hyp_6 k)),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        combinatorics_graph_eventually_lem_2 hS ((mvpolyPolyDef_1014 hM ρ b Qs : mvpolyPolyDef_804 hM ρ) *
          (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k) : mvpolyPolyDef_804 hM ρ))
          (-((mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ) *
          (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_804 hM ρ)))),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        combinatorics_graph_eventually_lem_12 hS ((mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ) *
          (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_804 hM ρ))),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        combinatorics_graph_eventually_lem_18 hS (mvpolyPolyDef_1014 hM ρ b Qs : mvpolyPolyDef_804 hM ρ)
          (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k) : mvpolyPolyDef_804 hM ρ)),
      combinatorics_graph_prop_lem_462 ((Filter.eventually_all (ι := ι)).2 fun k =>
        combinatorics_graph_eventually_lem_18 hS (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ)
          (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_804 hM ρ))]
      with z hz hs ht hx hy matrix_linear_le_lem_250 hneg hm1 matrix_linear_eq_zero_lem_508
    have hk : ∀ k, matrixDef_862 i τ ((mvpolyPolyDef_1014 hM ρ b Qs * mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k) -
        mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 * mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_1234 hM ρ b) :
          mvpolyPolyDef_804 hM ρ) z =
        eval (matrixDef_150 M τ b z) Ps * eval (matrixDef_150 M τ b z) (map i (h_mvpoly_poly_eq_hyp_28 k)) -
        eval (matrixDef_150 M τ b z) ArtinGaloisNs1088 * eval (matrixDef_150 M τ b z) (map i (h_mvpoly_poly_hyp_6 k)) := by
      intro k
      have : ((mvpolyPolyDef_1014 hM ρ b Qs * mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k) -
          mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 * mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_1234 hM ρ b) :
            mvpolyPolyDef_804 hM ρ) =
          (mvpolyPolyDef_1014 hM ρ b Qs : mvpolyPolyDef_804 hM ρ) *
            (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_eq_hyp_28 k) : mvpolyPolyDef_804 hM ρ) +
          -((mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ) *
            (mvpolyPolyDef_1014 hM ρ b (h_mvpoly_poly_hyp_6 k) : mvpolyPolyDef_804 hM ρ)) := by
        push_cast
        ring
      rw [this, matrix_linear_le_lem_250 k, hneg k, hm1 k, matrix_linear_eq_zero_lem_508 k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, h_mvpoly_poly_eq_hyp_28, h_mvpoly_poly_hyp_6, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort MatrixLinearNs746.support (fun d => MatrixLinearNs746.coeff d * (eval (matrixDef_150 M τ b z) Ps *
        eval (matrixDef_150 M τ b z) (monomial d 1))),
      Finset.sum_coe_sort CoreArithmeticNs4006.support (fun d => CoreArithmeticNs4006.coeff d * (eval (matrixDef_150 M τ b z) ArtinGaloisNs1088 *
        eval (matrixDef_150 M τ b z) (monomial d 1)))]
    have e1 := supp_coeff_mem_of_mvpoly_poly_lem_104 (matrixDef_150 M τ b z) MatrixLinearNs746
    have e2 := supp_coeff_mem_of_mvpoly_poly_lem_104 (matrixDef_150 M τ b z) CoreArithmeticNs4006
    have h := h_eq_hyp_9734 z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, h_mvpoly_poly_eq_hyp_28, Sum.elim_inl, Sum.elim_inr, artin_galois_eq_of_mvpoly_poly_lem_304 φ z₀ h_mvpoly_poly_hyp_50 h_step_hyp_12776, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort MatrixLinearNs746.support (fun d => MatrixLinearNs746.coeff d *
      eval (matrixDef_150 M τ b z₀) (monomial d 1)), ← supp_coeff_mem_of_mvpoly_poly_lem_104]
    exact h_ne_zero_hyp_1544
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ h_step_hyp_45786 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (mvpolyPolyDef_1014 hM ρ b MatrixLinearNs972 : mvpolyPolyDef_804 hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem, h]

end Arithmetic2.AbelianHeights
