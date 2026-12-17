import Proofs.NumberField.NumberFieldMatrixDet14
import Proofs.NumberField.NumberFieldPlacePolyEq4

namespace AuxNs4304

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open aux_sym_4157 aux_sym_5167.AuxNs919 in
private theorem finrank_iff_of_number_field_lem {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem of_number_field_lem_71 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem AuxNs4488.aux_lem_5438 (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := of_number_field_lem_71 i j
  rw [finrank_iff_of_number_field_lem] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, finrank_iff_of_number_field_lem.2 ((aux_sym_5167.AuxNs919.aux_eq_lem_6672 φ x).trans_le hx),
    finrank_iff_of_number_field_lem.2 ((aux_sym_5167.AuxNs919.aux_eq_lem_6672 ψ y).trans_le hy)⟩

theorem AuxNs4488.mono (h : AuxNs4488 B z) (hB : B ≤ B') : AuxNs4488 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem AuxNs4488.map (h : AuxNs4488 B z) (σ : RingAut ℂ) : AuxNs4488 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem AuxNs4488.aux_lem_21 (h : AuxNs4488 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem AuxNs4488.aux_le_lem_4823 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : AuxNs4488 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := of_number_field_lem_71 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [finrank_iff_of_number_field_lem] at hy ⊢
  rwa [← aux_sym_5167.AuxNs919.aux_eq_lem_6672 φ, hxy, aux_sym_5167.AuxNs919.aux_eq_lem_6672]

theorem AuxNs4488.mul (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) : AuxNs4488 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.aux_lem_5438 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem AuxNs4488.add (h : AuxNs4488 B z) (h' : AuxNs4488 B' w) : AuxNs4488 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.aux_lem_5438 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem aux_lem_14188 (t : ℕ) : AuxNs4488 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, finrank_iff_of_number_field_lem.2 (aux_sym_5167.AuxNs919.aux_lem_21960 t)⟩

theorem AuxNs4488.aux_decl_100 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, AuxNs4488 B (z j)) : AuxNs4488 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem AuxNs4488.aux_sym_39 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, AuxNs4488 B (z j)) : AuxNs4488 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using aux_lem_14188 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem AuxNs4488.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, AuxNs4488 B (ω j))
    (h' : ∀ j, AuxNs4488 B' (z j)) : AuxNs4488 (aux_decl_888 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : AuxNs4488 (B * B + B') (ω j ^ i * z j) := by
    have p := AuxNs4488.aux_decl_100 (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (AuxNs4488.aux_sym_39 term).mono ?_
  rw [aux_decl_888]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem finrank_card_le_of_number_field_lem_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, AuxNs4488 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := AuxNs401.sum_le_lem_397 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).aux_le_lem_4823

end AuxNs4304
