import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2078
import Proofs.AbelianHeights.GoodReductionNormInfPlace

namespace CoreArithmeticNs2522

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open AbcStatement Arithmetic2.GoodReduction in
private theorem log_height_finrank_iff_lem {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem artin_galois_prop_lem_2378 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem ArtinGaloisNs2078.core_arithmetic_le_lem_1182 (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := artin_galois_prop_lem_2378 i j
  rw [log_height_finrank_iff_lem] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, log_height_finrank_iff_lem.2 ((Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 φ x).trans_le hx),
    log_height_finrank_iff_lem.2 ((Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 ψ y).trans_le hy)⟩

theorem ArtinGaloisNs2078.mono (h : ArtinGaloisNs2078 B z) (hB : B ≤ B') : ArtinGaloisNs2078 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem ArtinGaloisNs2078.map (h : ArtinGaloisNs2078 B z) (σ : RingAut ℂ) : ArtinGaloisNs2078 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem ArtinGaloisNs2078.polynomial_rings_eq_lem_8 (h : ArtinGaloisNs2078 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem ArtinGaloisNs2078.log_height_finrank_le_lem_36 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : ArtinGaloisNs2078 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := artin_galois_prop_lem_2378 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [log_height_finrank_iff_lem] at hy ⊢
  rwa [← Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410 φ, hxy, Arithmetic2.GoodReduction.linear_recurrence_eq_lem_410]

theorem ArtinGaloisNs2078.mul (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) : ArtinGaloisNs2078 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.core_arithmetic_le_lem_1182 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem ArtinGaloisNs2078.add (h : ArtinGaloisNs2078 B z) (h' : ArtinGaloisNs2078 B' w) : ArtinGaloisNs2078 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.core_arithmetic_le_lem_1182 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem prod_eq_lem_232 (t : ℕ) : ArtinGaloisNs2078 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, log_height_finrank_iff_lem.2 (Arithmetic2.GoodReduction.log_abs_le_lem_140 t)⟩

theorem ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArtinGaloisNs2078 B (z j)) : ArtinGaloisNs2078 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem ArtinGaloisNs2078.core_arithmetic_prop_lem_8 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArtinGaloisNs2078 B (z j)) : ArtinGaloisNs2078 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using prod_eq_lem_232 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem ArtinGaloisNs2078.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, ArtinGaloisNs2078 B (ω j))
    (h' : ∀ j, ArtinGaloisNs2078 B' (z j)) : ArtinGaloisNs2078 (abelianHeightsDef_662 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : ArtinGaloisNs2078 (B * B + B') (ω j ^ i * z j) := by
    have p := ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (ArtinGaloisNs2078.core_arithmetic_prop_lem_8 term).mono ?_
  rw [abelianHeightsDef_662]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem log_height_finrank_card_le_lem_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, ArtinGaloisNs2078 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := MatrixLinearNs122.log_height_sum_le_lem_30 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_finrank_le_lem_36

end CoreArithmeticNs2522
