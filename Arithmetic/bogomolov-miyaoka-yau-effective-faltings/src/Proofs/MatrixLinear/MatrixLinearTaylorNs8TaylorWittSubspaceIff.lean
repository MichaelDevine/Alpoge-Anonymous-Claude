import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.MatrixLinearTaylorNs8
open NumberField Module MvPolynomial

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

theorem witt_subspace_iff_of_mvpoly_poly_lem_2 {m : ℕ} {η η' : MvPolynomial (Fin r) R} : MatrixLinearTaylorNs6 m η η' ↔ MatrixLinearTaylorNs6 m (η - η') 0
    := by
  unfold MatrixLinearTaylorNs6
  simp [sub_eq_zero]

theorem MatrixLinearTaylorNs6.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m η η') (h' : MatrixLinearTaylorNs6 m
    η' η'') :
    MatrixLinearTaylorNs6 m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem MatrixLinearTaylorNs6.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m η η') : MatrixLinearTaylorNs6 m η' η :=
  fun μ hμ => (h μ hμ).symm

theorem MatrixLinearTaylorNs6.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m η η') (hk : k ≤ m) :
    MatrixLinearTaylorNs6 k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)

theorem MatrixLinearTaylorNs6.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m α β) (h' : MatrixLinearTaylorNs6 m γ ε) :
    MatrixLinearTaylorNs6 m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, MatrixLinearTaylorNs6 m (α i) (β i)) : MatrixLinearTaylorNs6 m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ

theorem MatrixLinearTaylorNs6.nat_deg_eq_lem {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : MatrixLinearTaylorNs6 m α β) :
    MatrixLinearTaylorNs6 m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]

theorem witt_subspace_prop_of_mvpoly_poly_lem_218 {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m α 0) (h' : MatrixLinearTaylorNs6 k β
    0) :
    MatrixLinearTaylorNs6 (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]

theorem MatrixLinearTaylorNs6.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 (m + 1) α β) (h0 :
    MatrixLinearTaylorNs6 m α 0)
    (h' : MatrixLinearTaylorNs6 (k + 1) α' β') (h_deriv_hyp_28 : MatrixLinearTaylorNs6 k α' 0) : MatrixLinearTaylorNs6 (m + k + 1) (α * α') (β * β') := by
  have hβ : MatrixLinearTaylorNs6 m β 0 := MatrixLinearTaylorNs6.trans' (MatrixLinearTaylorNs6.symm' (MatrixLinearTaylorNs6.mono h (Nat.le_succ m))) h0
  rw [witt_subspace_iff_of_mvpoly_poly_lem_2] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := witt_subspace_prop_of_mvpoly_poly_lem_218 h h_deriv_hyp_28
  have h2 := witt_subspace_prop_of_mvpoly_poly_lem_218 hβ h'
  have h3 := MatrixLinearTaylorNs6.add (MatrixLinearTaylorNs6.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (MatrixLinearTaylorNs6.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3

theorem MatrixLinearTaylorNs6.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 (k + 1) α β) (h0 : MatrixLinearTaylorNs6 k α
    0) (n : ℕ) :
    MatrixLinearTaylorNs6 (n * k + 1) (α ^ n) (β ^ n) ∧ MatrixLinearTaylorNs6 (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨MatrixLinearTaylorNs6.mul ih.1 ih.2 h h0, witt_subspace_prop_of_mvpoly_poly_lem_218 ih.2 h0⟩

theorem MatrixLinearTaylorNs6.submodule_card_abs_ne_zero_lem {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, MatrixLinearTaylorNs6 2 (α i) (β i)) (h0 : ∀ i ∈ t, MatrixLinearTaylorNs6 1 (α i) 0) :
    MatrixLinearTaylorNs6 (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      MatrixLinearTaylorNs6 (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := MatrixLinearTaylorNs6.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨MatrixLinearTaylorNs6.mul hp.1 hp.2 ih'.1 ih'.2, witt_subspace_prop_of_mvpoly_poly_lem_218 hp.2 ih'.2⟩

theorem coeff_sum_mem_of_mvpoly_poly_lem_24 {a : ℕ} {η : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 a η 0) :
    MatrixLinearTaylorNs6 (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ coeff_ne_zero_of_val_lem
      exact ite_eq_right_iff.mpr fun h => absurd h coeff_ne_zero_of_val_lem
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩

end ConvexMeasureNs280

section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_22 (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    MatrixLinearTaylorNs6 1 (mvpolyPolyMvpolyDef_258 s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold mvpolyPolyMvpolyDef_258
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [NumberField F] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_140 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (P + Q) = mvpolyPolyMvpolyDef_258 s P + mvpolyPolyMvpolyDef_258 s Q := map_add _ P Q

omit [NumberField F] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_278 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (P * Q) = mvpolyPolyMvpolyDef_258 s P * mvpolyPolyMvpolyDef_258 s Q := map_mul _ P Q

omit [NumberField F] in
theorem sum_mem_of_mvpoly_poly_lem_72 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (∑ i ∈ t, P i) = ∑ i ∈ t, mvpolyPolyMvpolyDef_258 s (P i) := map_sum _ P t

omit [NumberField F] in
theorem prod_mem_of_mvpoly_poly_lem_4 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : mvpolyPolyMvpolyDef_258 s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, mvpolyPolyMvpolyDef_258 s (P i) ^ n i := by
  simp only [mvpolyPolyMvpolyDef_258, map_prod, map_pow]

omit [NumberField F] in
theorem prod_mem_of_mvpoly_poly_lem_34 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (∏ i ∈ t, P i) = ∏ i ∈ t, mvpolyPolyMvpolyDef_258 s (P i) := map_prod _ P t

omit [NumberField F] in
theorem sum_prod_prop_of_mvpoly_poly_lem {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      MatrixLinearTaylorNs6 (n + 1) (mvpolyPolyMvpolyDef_258 s x) (∑ f, C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) := by
  classical
  have h_le_hyp_2576 : ∀ j, MatrixLinearTaylorNs6 1 (mvpolyPolyMvpolyDef_258 s (κ j)) 0 := fun j => by
    have h := matrix_linear_prop_of_mvpoly_poly_lem_22 s (κ j)
    rwa [hκ j, map_zero] at h
  have witt_subspace_eq_zero_lem_174 : ∀ α : MvPolynomial (Fin r) (𝓞 F), MatrixLinearTaylorNs6 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (i : ℕ) (f : Fin i → ι), MatrixLinearTaylorNs6 i (mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => witt_subspace_eq_zero_lem_174 _
    | succ i ih =>
      intro f
      have h := witt_subspace_prop_of_mvpoly_poly_lem_218 (h_le_hyp_2576 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, mvpolyPolyMvpolyDef_258, map_mul] using h
  have h_abs_hyp_36 : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      MatrixLinearTaylorNs6 i (∑ f, C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using witt_subspace_prop_of_mvpoly_poly_lem_218 (witt_subspace_eq_zero_lem_174 (C (q f))) (mvpoly_poly_tot_deg_le_lem_206 i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      MatrixLinearTaylorNs6 (n + 1) (mvpolyPolyMvpolyDef_258 s x) (∑ f, C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [mvpolyPolyMvpolyDef_258] using matrix_linear_prop_of_mvpoly_poly_lem_22 s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := MatrixLinearTaylorNs6.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [mvpolyPolyMvpolyDef_258, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * mvpolyPolyMvpolyDef_258 s (κ j) with h_step_hyp_60346
    set MatrixLinearNs2108 : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (f k)) with h_step_hyp_21066
    have hA : MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s (∑ j, c j * κ j)) A := by
      have h := MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 (m := 2) (Finset.univ : Finset ι)
        (α := fun j => mvpolyPolyMvpolyDef_258 s (c j) * mvpolyPolyMvpolyDef_258 s (κ j))
        (β := fun j => C (aeval s (c j)) * mvpolyPolyMvpolyDef_258 s (κ j))
        (fun j _ => MatrixLinearTaylorNs6.mul (m := 0) (k := 1) (matrix_linear_prop_of_mvpoly_poly_lem_22 s (c j)) (witt_subspace_eq_zero_lem_174 _)
          (fun μ _ => rfl) (h_le_hyp_2576 j))
      rw [h_step_hyp_60346]
      simpa only [mvpolyPolyMvpolyDef_258, map_sum, map_mul] using h
    have h_ne_zero_hyp_1368 : MatrixLinearTaylorNs6 1 A 0 := by
      have h := MatrixLinearTaylorNs6.core_arithmetic_prop_lem_8 (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * mvpolyPolyMvpolyDef_258 s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using witt_subspace_prop_of_mvpoly_poly_lem_218 (witt_subspace_eq_zero_lem_174 (C (aeval s (c j)))) (h_le_hyp_2576
            j))
      rw [h_step_hyp_60346]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : MatrixLinearTaylorNs6 1 (mvpolyPolyMvpolyDef_258 s (∑ j, c j * κ j)) 0 := MatrixLinearTaylorNs6.trans' (MatrixLinearTaylorNs6.mono hA (by
        norm_num)) h_ne_zero_hyp_1368
    have hx0 : MatrixLinearTaylorNs6 i (mvpolyPolyMvpolyDef_258 s x) 0 := MatrixLinearTaylorNs6.trans' (MatrixLinearTaylorNs6.mono hq (Nat.le_succ i)) (h_abs_hyp_36 i q)
    have h := MatrixLinearTaylorNs6.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * MatrixLinearNs2108 = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * mvpolyPolyMvpolyDef_258 s (∏ k, κ (g k)) := by
      rw [h_step_hyp_60346, h_step_hyp_21066, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        mvpolyPolyMvpolyDef_258, map_mul]
      ring
    rw [← hsum]
    simpa only [mvpolyPolyMvpolyDef_258, map_mul] using h

end Taylor


section Bounds
variable {r : ℕ} {ℓ : ℝ}

theorem MatrixLinearTaylorNs2.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : MatrixLinearTaylorNs2 ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : MatrixLinearTaylorNs2 ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

theorem MatrixLinearTaylorNs2.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : MatrixLinearTaylorNs2 ℓ k P B)
    (h' : MatrixLinearTaylorNs2 ℓ k P' B') : MatrixLinearTaylorNs2 ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)

theorem MatrixLinearTaylorNs2.core_arithmetic_prop_lem_8 {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, MatrixLinearTaylorNs2 ℓ k (P i) (B i)) : MatrixLinearTaylorNs2 ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact MatrixLinearTaylorNs2.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))

theorem mvpoly_poly_exp_le_lem_8 : MatrixLinearTaylorNs2 (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp

theorem MatrixLinearTaylorNs2.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k'
        P' B' →
      MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : MatrixLinearTaylorNs2 ℓ k p b) (n : ℕ) :
    MatrixLinearTaylorNs2 ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (mvpoly_poly_exp_le_lem_8 (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine MatrixLinearTaylorNs2.mono h1 (le_of_eq (by ring)) ?_
    have h_le_hyp_5810 : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg h_le_hyp_5810 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem MatrixLinearTaylorNs2.submodule_card_abs_ne_zero_lem
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k'
        P' B' →
      MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, MatrixLinearTaylorNs2 ℓ k (p i) b) :
    MatrixLinearTaylorNs2 ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (mvpoly_poly_exp_le_lem_8 (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := MatrixLinearTaylorNs2.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine MatrixLinearTaylorNs2.mono h1 (le_of_eq (by ring)) ?_
      have h_le_hyp_5810 : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg h_le_hyp_5810 hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]

end Bounds

end Arithmetic2.AllDegreesForm.MatrixLinearTaylorNs8
