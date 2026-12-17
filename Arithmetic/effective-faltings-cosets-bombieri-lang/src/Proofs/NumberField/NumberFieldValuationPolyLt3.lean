module
public import Proofs.NumberField.NumberFieldPolyFinrank20

@[expose] public section

namespace AuxNs3019.AuxNs3904

open NumberField IsDedekindDomain Polynomial WithZero

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)

private theorem aux_lt_lem_702 [Nontrivial Γ₀] {x y : R} (hx : v x ≤ 1)
    (hy : v y ≤ 1) (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hx).trans_lt ih
    · exact (mul_le_of_le_one_right' ((v.map_pow _ _).trans_le (pow_le_one' hy _))).trans_lt hxy

private theorem eval_le_of_coeff_lem {P : R[X]} (hP : ∀ k, v (P.coeff k) ≤ 1) {x : R}
    (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP k) (pow_le_one' hx _)

private theorem eval_lt_of_poly_coeff_lem_2 [Nontrivial Γ₀] {P : R[X]}
    (hP : ∀ k, v (P.coeff k) ≤ 1) {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v (P.eval x - P.eval y) < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun k _ ↦ ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hP k)).trans_lt (aux_lt_lem_702 v hx hy hxy k)

end Congruence

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem log_lt_lem_4 {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem log_le_lem_368 {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem aux_le_lem_965 {y : F} (hy0 : y ≠ 0) (hy : v.valuation F y < 1) :
    1 ≤ aux_sym_9305 v y := by
  have := log_lt_lem_4 ((Valuation.ne_zero_iff _).2 hy0) hy
  rw [aux_sym_9305]
  omega

private theorem log_eq_lem_94 {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

private theorem aux_sym_2762 {τ : F ≃ₐ[ℚ] F} {A B : F[X]} {z a : F}
    (ha : v.valuation F a ≤ 1) (h_step_1968 : v.valuation F (τ a) ≤ 1)
    (hA : ∀ k, v.valuation F (A.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (h_step_20551 : aux_sym_9266 A B a (τ a) = 0) (hsq : ∃ q : ℚ, (z - a) * τ (z - a) = (q : F) ^ 2)
    (hza : z ≠ a) (h_step_26621 : log (v.valuation F (z - a)) = -1) :
    1 < v.valuation F (τ z) ∨ v.valuation F (aux_sym_9266 A B z (τ z)) < 1 := by
  obtain ⟨q, hq⟩ := hsq
  have h_step_31128 : τ (z - a) ≠ 0 := (map_ne_zero τ).2 (sub_ne_zero.2 hza)
  have heven := log_eq_lem_94 v (sub_ne_zero.2 hza) h_step_31128 hq
  rw [map_sub τ] at heven
  rcases lt_trichotomy (v.valuation F (τ z - τ a)) 1 with hlt | heq | hgt
  · right
    have h_step_20832 : v.valuation F (z - a) < 1 := by
      have h := (log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hza))).1
        (show log (v.valuation F (z - a)) < 0 by omega)
      simpa using h
    have h_step_25136 : v.valuation F (τ z) ≤ 1 := by
      simpa using Valuation.map_add_le _ hlt.le h_step_1968
    have hL : aux_sym_9266 A B z (τ z) = (z - a) * A.eval (τ z) +
        a * (A.eval (τ z) - A.eval (τ a)) + (B.eval (τ z) - B.eval (τ a)) := by
      rw [← sub_zero (aux_sym_9266 A B z (τ z)), ← h_step_20551, aux_sym_9266, aux_sym_9266]
      ring
    rw [hL]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (eval_le_of_coeff_lem _ hA h_step_25136)).trans_lt h_step_20832
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ha).trans_lt
        (eval_lt_of_poly_coeff_lem_2 _ hA h_step_25136 h_step_1968 hlt)
    · exact eval_lt_of_poly_coeff_lem_2 _ hB h_step_25136 h_step_1968 hlt
  · rw [heq, log_one] at heven
    omega
  · left
    by_contra h
    exact absurd hgt (not_lt.2 (Valuation.map_sub_le _ (not_lt.1 h) h_step_1968))

open scoped Classical in
theorem aux_lem_12834 : numberFieldPolyAlgHomDef := by
  intro F _ _ τ M p A B v z hR _ hA hB hL hsq h_step_27280 h_step_51729 h_step_31735
  have h_step_40546 : ∀ i, p i ∈ algHomFinsetDef_11 τ p := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_step_15304 : ∀ i, τ (p i) ∈ algHomFinsetDef_11 τ p := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ τ (p j)) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p,
      (if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have h_step_18726 : 0 ≤ (if 1 < v.valuation F z then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have h_step_11717 : 0 ≤ (if 1 < v.valuation F (τ z) then (1 : ℝ) else 0) :=
    ite_nonneg zero_le_one le_rfl
  have h_step_14704 : (0 : ℝ) ≤ aux_sym_9305 v (aux_sym_9266 A B z (τ z)) := Nat.cast_nonneg _
  have h_step_1239 : (0 : ℝ) ≤ ∑ i, (aux_sym_9305 v (z - p i) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hz : 1 < v.valuation F z
  · simp only [hz, ↓reduceIte]
    linarith
  obtain ⟨ρ, h_step_49983, hρ⟩ := h_step_31735.resolve_left hz
  by_cases h_step_2065 : ρ ∈ Finset.univ.image p
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_step_2065
    have hzi : z ≠ p i := fun h ↦ h_step_27280 (h ▸ h_step_40546 i)
    have hi : (aux_sym_9305 v (z - p i) : ℝ) ≤ ∑ j, (aux_sym_9305 v (z - p j) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (aux_sym_9305 v (z - p j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have h1 := aux_le_lem_965 v (sub_ne_zero.2 hzi) hρ
    by_cases h2 : 2 ≤ aux_sym_9305 v (z - p i)
    · have h2' : (2 : ℝ) ≤ aux_sym_9305 v (z - p i) := by exact_mod_cast h2
      linarith
    have h_step_26621 : log (v.valuation F (z - p i)) = -1 := by
      have := log_le_lem_368 hρ.le
      rw [aux_sym_9305] at h1 h2
      omega
    rcases aux_sym_2762 v (hR _ (h_step_40546 i)) (hR _ (h_step_15304 i)) hA hB (hL i) (hsq i) hzi
      h_step_26621 with h_step_25136 | h_step_55136
    · simp only [h_step_25136, ↓reduceIte]
      linarith
    · have h_step_48525 : (1 : ℝ) ≤ aux_sym_9305 v (z - p i) := by exact_mod_cast h1
      have aux_sym_9303 : (1 : ℝ) ≤ aux_sym_9305 v (aux_sym_9266 A B     z (τ z)) := by
        exact_mod_cast aux_le_lem_965 v h_step_51729 h_step_55136
      linarith
  · have h_step_36804 := Finset.single_le_sum
      (f := fun ρ ↦ if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (Finset.mem_sdiff.2 ⟨h_step_49983, h_step_2065⟩)
    simp only [hρ, ↓reduceIte] at h_step_36804
    linarith

end AuxNs3019.AuxNs3904
