module
public import Proofs.MvPolynomial.MvpolyMatrixDet93
public import Proofs.Measure.MeasureIntermediateFieldMvpoly2
public import Proofs.Measure.MeasurableMeasureComplexEqZero
public import Proofs.Measure.MeasureMvpolyRingHom3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology MeasureIntermediateFieldNs3

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
  {hM : 0 < M} {b : aux_sym_10374 g M}

private abbrev matrixComplexDef_28 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z : Fin g → ℂ) : aux_sym_10374 g M → ℂ :=
  fun c => aux_sym_3667 M τ z c / aux_sym_3667 M τ z b

private def mvpolyAlgHomDef_7 (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (b c : aux_sym_10374 g M) : aux_sym_9361 hM ρ b :=
  ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def mvpolyAlgHomAevalDef_28 (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (b : aux_sym_10374 g M) (Q : MvPolynomial (aux_sym_10374 g M) L) : aux_sym_9361 hM ρ b :=
  aeval (mvpolyAlgHomDef_7 hM ρ b) Q

private theorem aux_ne_zero_lem_149 (hb : auxDef_13540 hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (aux_sym_5276 hM)) ≠ 0 := by
  have h1 : ((auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem aux_lem_15719 (hb : auxDef_13540 hM ρ b ≠ 0) (c : aux_sym_10374 g M) :
    ((auxDef_13540 hM ρ c / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (aux_ne_zero_lem_149 hb).2
  change (ρ (X c) / ρ (X (aux_sym_5276 hM))) / (ρ (X b) / ρ (X (aux_sym_5276 hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem eventually_lem_9 (hS : AuxNs1802 i τ ρ) (hb : auxDef_13540 hM ρ b ≠ 0)
    (c : aux_sym_10374 g M) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (auxDef_13540 hM ρ c / auxDef_13540 hM ρ b) z =
      aux_sym_3667 M τ z c / aux_sym_3667 M τ z b := by
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS (aux_ne_zero_lem_149 hb).1 (aux_lem_15719 hb c)]
    with z hz
  change mvpolyMatrixRingHomDef_9 i τ ρ
    ((auxDef_13540 hM ρ c / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = _
  rw [hz.2]
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3]

private theorem eventually_eval_of_mvpoly_lem (hS : AuxNs1802 i τ ρ) (hb : auxDef_13540 hM ρ b ≠ 0)
    (Q : MvPolynomial (aux_sym_10374 g M) L) :
    ∀ᶠ z in measureComplexFilterDef g,
      matrixRingHomComplexDef_15 i τ ((mvpolyAlgHomAevalDef_28 hM ρ b Q : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z =
        eval (matrixComplexDef_28 M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS a] with z hz
    simpa [mvpolyAlgHomAevalDef_28] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_eq_lem_6 hS (mvpolyAlgHomAevalDef_28 hM ρ b p : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
      (mvpolyAlgHomAevalDef_28 hM ρ b q)] with z h1 h2 h3
    have : ((mvpolyAlgHomAevalDef_28 hM ρ b (p + q) : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
        (mvpolyAlgHomAevalDef_28 hM ρ b p : intermediateFieldMvpolyAlgHomDef_5 hM ρ) + mvpolyAlgHomAevalDef_28 hM ρ b q := by
      simp [mvpolyAlgHomAevalDef_28]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, eventually_lem_9 hS hb c,
      eventually_eq_lem_32 hS (mvpolyAlgHomAevalDef_28 hM ρ b p : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
        (auxDef_13540 hM ρ c / auxDef_13540 hM ρ b)] with z h1 h2 h3
    have : ((mvpolyAlgHomAevalDef_28 hM ρ b (p * X c) : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
        (mvpolyAlgHomAevalDef_28 hM ρ b p : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
          (auxDef_13540 hM ρ c / auxDef_13540 hM ρ b) := by
      simp [mvpolyAlgHomAevalDef_28, mvpolyAlgHomDef_7]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem eval_eq_of_mvpoly_ring_hom_lem_24 (φ : aux_sym_9361 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (h_step_18507 : ∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a)
    (h_step_16293 : ∀ c, φ (mvpolyAlgHomDef_7 hM ρ b c) = aux_sym_3667 M τ z₀ c / aux_sym_3667 M τ z₀ b)
    (Q : MvPolynomial (aux_sym_10374 g M) L) :
    φ (mvpolyAlgHomAevalDef_28 hM ρ b Q) = eval (matrixComplexDef_28 M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvpolyAlgHomAevalDef_28, h_step_18507]
  | add p q hp hq => simp only [mvpolyAlgHomAevalDef_28, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [mvpolyAlgHomAevalDef_28, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, h_step_16293]

private theorem mvpoly_ne_zero_lem_29 (hb : auxDef_13540 hM ρ b ≠ 0) (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ Qs aux_sym_3604 : MvPolynomial (aux_sym_10374 g M) L,
      ((mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 ∧
      r * (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : aux_sym_9361 hM ρ b) = mvpolyAlgHomAevalDef_28 hM ρ b Qs := by
  have h0 := (aux_ne_zero_lem_149 hb).2
  have aux_sym_3753 : auxDef_13540 hM ρ (aux_sym_5276 hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs aux_sym_3604 : MvPolynomial (aux_sym_10374 g M) L,
      ((mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : aux_sym_9361 hM ρ b) =
        mvpolyAlgHomAevalDef_28 hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (aux_sym_5276 hM), ?_, ?_⟩
    · simp only [mvpolyAlgHomAevalDef_28, aeval_X, mvpolyAlgHomDef_7, aux_sym_3753]
      exact div_ne_zero one_ne_zero hb
    · simp only [mvpolyAlgHomAevalDef_28, aeval_X, mvpolyAlgHomDef_7, aux_sym_3753]
      change auxDef_13540 hM ρ c * (1 / auxDef_13540 hM ρ b) = auxDef_13540 hM ρ c / auxDef_13540 hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [mvpolyAlgHomAevalDef_28], ?_⟩
    simp only [mvpolyAlgHomAevalDef_28, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [mvpolyAlgHomAevalDef_28, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [mvpolyAlgHomAevalDef_28, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (mvpolyAlgHomDef_7 hM ρ b) t₂) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * h₁ +
        (↑(aeval (mvpolyAlgHomDef_7 hM ρ b) t₁) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((mvpolyAlgHomAevalDef_28 hM ρ b s₁ : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = 0
    · refine ⟨0, 1, by simp [mvpolyAlgHomAevalDef_28], ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, mvpolyAlgHomAevalDef_28, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [mvpolyAlgHomAevalDef_28, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [mvpolyAlgHomAevalDef_28, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
          (↑(aeval (mvpolyAlgHomDef_7 hM ρ b) t₂) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) * h₁ +
        (↑(aeval (mvpolyAlgHomDef_7 hM ρ b) s₁) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * h₂

private theorem complex_sum_ne_zero_of_ring_hom_lem (hS : AuxNs1802 i τ ρ)
    (h_step_23585 : ∀ (n : ℕ) (r : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : aux_sym_9361 hM ρ b →+* ℂ)
    (hAlg : ∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
      ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k)
    (s t : aux_sym_9361 hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → aux_sym_9361 hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        matrixRingHomComplexDef_15 i τ ((s * x j - t * y j : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : aux_sym_9361 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz aux_sym_8036
    set w : Fin (n + 1) → aux_sym_9361 hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at aux_sym_8036
    obtain ⟨e, he, h_step_10306, hsum⟩ := h_step_23585 (n + 1) (fun k => (w k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h_step_10306
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → aux_sym_9361 hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = 0 := by
      have : ((∑ k, a k * w k : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
          (∑ k, e k * (w k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) / e j := by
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
    have hA : ∀ᵐ z, ∑ k, φ (a k) * matrixRingHomComplexDef_15 i τ (w k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (0 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = 0 := by
        filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [of_complex_eventually_lem_4 (eventually_sum_eq_of_finset_lem_4 hS Finset.univ
          (fun k => (a k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * (w k : intermediateFieldMvpolyAlgHomDef_5 hM ρ))),
        of_complex_eventually_lem_4 ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          eventually_eq_lem_32 hS (a k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), of_complex_eventually_lem_4 h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * (w k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show matrixRingHomComplexDef_15 i τ (a k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply aux_sym_8036
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem ne_zero_of_ring_hom_complex_lem_3 (hS : AuxNs1802 i τ ρ)
    (h_step_23585 : ∀ (n : ℕ) (r : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : aux_sym_9361 hM ρ b →+* ℂ)
    (hAlg : ∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
      ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k)
    (s t : aux_sym_9361 hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → aux_sym_9361 hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        matrixRingHomComplexDef_15 i τ ((s * x j - t * y j : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = 0)
    (aux_sym_8036 : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : aux_sym_9361 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine complex_sum_ne_zero_of_ring_hom_lem hS h_step_23585 φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      matrixRingHomComplexDef_15 i τ ((s * x j - t * y j : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem coeff_eval_eq_of_mvpoly_lem_9 {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem aeval_eval_of_mvpoly_lem_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : aux_sym_10374 g M) (P : MvPolynomial (aux_sym_10374 g M) ℂ) (w : auxDef_10777 M τ b) :
    aeval (matrixComplexDef_53 M τ b) P w = eval (matrixComplexDef_28 M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, matrixComplexDef_53, matrixComplexDef_28]

theorem aux_lem_23142 : matrixComplexDef_43 := by
  intro hAn h_step_23585 hDiv g
  obtain ⟨M₁, hM₁, h_step_23585⟩ := h_step_23585 g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ h_step_18507 hAlg hz₀ h_step_16293 r hr
  obtain ⟨H, U, hU, h_step_39225, h_step_13979, hae⟩ := hr
  have h_step_29347 := h_step_23585 M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => aux_sym_3667 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : AuxNs1802 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => aux_lem_11528 hAn aux_lem_19742 g M τ hτ L i Q hQ⟩
  have h_step_11290 : ∀ c, φ (mvpolyAlgHomDef_7 hM ρ b c) =
      aux_sym_3667 M τ z₀ c / aux_sym_3667 M τ z₀ b := h_step_16293
  have hb : auxDef_13540 hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_step_11290 b
    have h2 : mvpolyAlgHomDef_7 hM ρ b b = 0 := Subtype.ext (by simp [mvpolyAlgHomDef_7, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, aux_sym_3604, h_step_40429, aux_sym_1417⟩ := mvpoly_ne_zero_lem_29 hb r
  set Ps := map i Qs
  set aux_sym_3628 := map i aux_sym_3604
  set V := U ∩ {z | aux_sym_3667 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      ContinuousOn (fun z => eval (matrixComplexDef_28 M τ b z) P)
        {z | aux_sym_3667 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have h_step_12015 : Set.EqOn (fun z => eval (matrixComplexDef_28 M τ b z) Ps)
      (fun z => eval (matrixComplexDef_28 M τ b z) aux_sym_3628 * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont aux_sym_3628).mono Set.inter_subset_right).mul
        (h_step_13979.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), matrixRingHomComplexDef_15 i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (of_complex_eventually_lem_4 (eventually_eval_of_mvpoly_lem hS hb Qs)),
      ae_restrict_of_ae (of_complex_eventually_lem_4 (eventually_eval_of_mvpoly_lem hS hb aux_sym_3604)),
      ae_restrict_of_ae (of_complex_eventually_lem_4 (eventually_eq_lem_32 hS r
        (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← aux_sym_1417, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (matrixComplexDef_53 M τ b) P ∈ matrixSubalgebraComplexDef M τ b := fun P => by
    rw [matrixSubalgebraComplexDef, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem aux_sym_3628⟩ ⟨H, h_step_13979 z₀ h_step_39225, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : auxDef_10777 M τ b) ∈ Subtype.val ⁻¹' U from h_step_39225)] with w hw
    rw [aeval_eval_of_mvpoly_lem_6, aeval_eval_of_mvpoly_lem_6]
    exact h_step_12015 ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : matrixSubalgebraComplexDef M τ b, ∃ P,
      (u : auxDef_10777 M τ b → ℂ) = aeval (matrixComplexDef_53 M τ b) P := fun u => by
    have : (u : auxDef_10777 M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (matrixComplexDef_53 M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨aux_sym_2591, h_step_32599⟩ := hsurj u
  obtain ⟨aux_sym_10993, h_step_22719⟩ := hsurj v
  have h_step_55675 : ∀ z, aux_sym_3667 M τ z b ≠ 0 →
      eval (matrixComplexDef_28 M τ b z) Ps * eval (matrixComplexDef_28 M τ b z) aux_sym_2591 =
        eval (matrixComplexDef_28 M τ b z) aux_sym_3628 * eval (matrixComplexDef_28 M τ b z) aux_sym_10993 := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, h_step_32599, h_step_22719] at this
    change aeval (matrixComplexDef_53 M τ b) Ps _ * _ = aeval (matrixComplexDef_53 M τ b) aux_sym_3628 _ * _
      at this
    simpa only [aeval_eval_of_mvpoly_lem_6] using this
  have h_step_42436 : eval (matrixComplexDef_28 M τ b z₀) aux_sym_2591 ≠ 0 := by
    have := hu0
    rw [h_step_32599, aeval_eval_of_mvpoly_lem_6] at this
    exact this
  set ι := aux_sym_2591.support ⊕ aux_sym_10993.support
  set c : ι → ℂ := Sum.elim (fun d => aux_sym_2591.coeff d) (fun d => aux_sym_10993.coeff d)
  set h_step_24266 : ι → MvPolynomial (aux_sym_10374 g M) L :=
    Sum.elim (fun d => monomial (d : aux_sym_10374 g M →₀ ℕ) 1) (fun _ => 0)
  set h_step_1566 : ι → MvPolynomial (aux_sym_10374 g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : aux_sym_10374 g M →₀ ℕ) 1)
  have h_step_28844 : ∀ᵐ z, aux_sym_3667 M τ z b ≠ 0 := by
    have := aux_lem_19742 g (fun z => aux_sym_3667 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (ne_zero_of_ring_hom_complex_lem_3 hS h_step_29347 φ hAlg (mvpolyAlgHomAevalDef_28 hM ρ b Qs)
    (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604) c (fun k => mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k))
    (fun k => mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [h_step_28844, of_complex_eventually_lem_4 (eventually_eval_of_mvpoly_lem hS hb Qs),
      of_complex_eventually_lem_4 (eventually_eval_of_mvpoly_lem hS hb aux_sym_3604),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eval_of_mvpoly_lem hS hb (h_step_24266 k)),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eval_of_mvpoly_lem hS hb (h_step_1566 k)),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eq_lem_6 hS ((mvpolyAlgHomAevalDef_28 hM ρ b Qs : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
          (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ))
          (-((mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
          (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)))),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eq_lem_20 hS ((mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
          (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ))),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eq_lem_32 hS (mvpolyAlgHomAevalDef_28 hM ρ b Qs : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
          (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)),
      of_complex_eventually_lem_4 ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_eq_lem_32 hS (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
          (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ))]
      with z hz hs ht hx hy aux_sym_1264 hneg hm1 aux_sym_3668
    have hk : ∀ k, matrixRingHomComplexDef_15 i τ ((mvpolyAlgHomAevalDef_28 hM ρ b Qs * mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k) -
        mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 * mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : aux_sym_9361 hM ρ b) :
          intermediateFieldMvpolyAlgHomDef_5 hM ρ) z =
        eval (matrixComplexDef_28 M τ b z) Ps * eval (matrixComplexDef_28 M τ b z) (map i (h_step_24266 k)) -
        eval (matrixComplexDef_28 M τ b z) aux_sym_3628 * eval (matrixComplexDef_28 M τ b z) (map i (h_step_1566 k)) := by
      intro k
      have : ((mvpolyAlgHomAevalDef_28 hM ρ b Qs * mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k) -
          mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 * mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : aux_sym_9361 hM ρ b) :
            intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
          (mvpolyAlgHomAevalDef_28 hM ρ b Qs : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
            (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_24266 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) +
          -((mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) *
            (mvpolyAlgHomAevalDef_28 hM ρ b (h_step_1566 k) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) := by
        push_cast
        ring
      rw [this, aux_sym_1264 k, hneg k, hm1 k, aux_sym_3668 k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, h_step_24266, h_step_1566, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort aux_sym_2591.support (fun d => aux_sym_2591.coeff d * (eval (matrixComplexDef_28 M τ b z) Ps *
        eval (matrixComplexDef_28 M τ b z) (monomial d 1))),
      Finset.sum_coe_sort aux_sym_10993.support (fun d => aux_sym_10993.coeff d * (eval (matrixComplexDef_28 M τ b z) aux_sym_3628 *
        eval (matrixComplexDef_28 M τ b z) (monomial d 1)))]
    have e1 := coeff_eval_eq_of_mvpoly_lem_9 (matrixComplexDef_28 M τ b z) aux_sym_2591
    have e2 := coeff_eval_eq_of_mvpoly_lem_9 (matrixComplexDef_28 M τ b z) aux_sym_10993
    have h := h_step_55675 z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, h_step_24266, Sum.elim_inl, Sum.elim_inr, eval_eq_of_mvpoly_ring_hom_lem_24 φ z₀ h_step_18507 h_step_11290, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort aux_sym_2591.support (fun d => aux_sym_2591.coeff d *
      eval (matrixComplexDef_28 M τ b z₀) (monomial d 1)), ← coeff_eval_eq_of_mvpoly_lem_9]
    exact h_step_42436
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ h_step_40429 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (mvpolyAlgHomAevalDef_28 hM ρ b aux_sym_3604 : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [aux_sym_1417, h]

end aux_sym_5167.aux_sym_6953
