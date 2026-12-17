import Proofs.Computability.ComputableListSum3
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe2

namespace AuxNs4304

open NumberField Height Module

open scoped IntermediateField

open private aux_lem_31664 from Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe2

theorem log_le_of_number_field_finrank_lem {d : ℕ} (F : Type) [Field F] [NumberField F] {μ : ℝ} (hd : finrank ℚ F ≤ d) (hμ : 0 ≤ μ)
    (h : ∀ φ ψ : F →ₐ[ℚ] ℂ, φ ≠ ψ → ∃ t, logHeight₁ t ≤ μ ∧ φ t ≠ ψ t) :
    Real.log |(discr F : ℝ)| ≤ auxDef_6428 d * (μ + 1) := by
  classical
  unfold auxDef_6428
  obtain ⟨φ₀⟩ : Nonempty (F →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  set H : ℕ := ⌈Real.exp μ⌉₊ with hH
  have hH₁ : 1 ≤ H := Nat.ceil_pos.2 (Real.exp_pos μ)
  obtain ⟨a, ia, aux_sym_2268, aux_sym_6198⟩ := aux_lem_31664 (B := H ^ 2) (by positivity) φ₀ (Finset.univ.erase φ₀) fun ψ hψ => by
    obtain ⟨t, ht, st⟩ := h φ₀ ψ (Finset.ne_of_mem_erase hψ).symm
    have h_step_47210 : mulHeight₁ t ≤ H := ((Real.log_le_iff_le_exp (mulHeight₁_pos t)).1 ht).trans (Nat.le_ceil _)
    obtain ⟨m, m₀, hm, it⟩ := exists_nat_le_mulHeight₁ t
    refine ⟨m * t, it, fun φ => ?_, ?_⟩
    · rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
      exact mul_le_mul (hm.trans h_step_47210) ((norm_le_of_ring_hom_complex_lem_13 φ t).trans h_step_47210) (norm_nonneg _) (by positivity)
    · simpa [m₀] using st
  have ga : ℚ⟮a⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) a φ₀).2
    fun ψ e => by_contra fun ne => aux_sym_6198 ψ (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ _⟩) e
  have card : (Finset.univ.erase φ₀).card ≤ d :=
    Finset.card_erase_le.trans ((AlgHom.card ℚ F ℂ).trans_le hd)
  have key := aux_sym_9224.AuxNs3433.aux_sym_2048 (B := (d ^ 2 + 1) * H ^ 2) ia ga hd (Nat.pos_of_ne_zero (by positivity)) fun φ => by
    refine (aux_sym_2268 φ).trans ?_
    push_cast
    gcongr
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast card) 2).trans (le_add_of_nonneg_right zero_le_one)
  set E : ℝ := Real.exp (μ + 1) with hE
  have nat : ∀ k : ℕ, (k : ℝ) ≤ E ^ k := fun k => by
    rw [hE, ← Real.exp_nat_mul]
    nlinarith [Real.add_one_le_exp (k * (μ + 1)), mul_nonneg k.cast_nonneg hμ]
  have h_step_45991 : (H : ℝ) ≤ E := by
    have h1 := (Nat.ceil_lt_add_one (Real.exp_pos μ).le).le
    have h2 := Real.one_le_exp hμ
    have h3 := Real.add_one_le_exp 1
    rw [hE, Real.exp_add]
    nlinarith
  have hB : (((d ^ 2 + 1) * H ^ 2 : ℕ) : ℝ) ≤ E ^ (d ^ 2 + 1 + 2) := by
    rw [Nat.cast_mul, pow_add E, Nat.cast_pow]
    exact mul_le_mul (nat _) (by gcongr) (by positivity) (by positivity)
  have pos : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  rw [Real.log_le_iff_le_exp pos, Real.exp_nat_mul, ← hE, ← Int.cast_abs, ← Nat.cast_natAbs]
  refine (Nat.cast_le.2 key).trans ?_
  generalize (d ^ 2 + 1) * H ^ 2 = B at hB
  generalize d ^ 2 + 1 + 2 = b at hB
  have h2 : (2 : ℝ) ≤ E ^ 2 := by exact_mod_cast nat 2
  have h3 : (d + 1 : ℝ) ≤ E ^ (d + 1) := by exact_mod_cast nat (d + 1)
  push_cast
  calc _ ≤ ((E ^ (d + 1) * ((E ^ b * E ^ 2) ^ d * E ^ (d + 1) * (E ^ b) ^ d)) ^ d) ^ d := by gcongr
    _ = _ := by simp only [← pow_add, ← pow_mul]

theorem number_field_finrank_ne_zero_lem_10 {d : ℕ} {L α ι : Type} [Field L] [NumberField L] [Fintype ι] {y : α → ι → L} {μ : ℝ}
    (hd : finrank ℚ L ≤ d) (hμ : 0 ≤ μ) (hy : ∀ j, logHeight (y j) ≤ μ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : F →+* L) (x : α → ι → F), finrank ℚ F ≤ d ∧
      Real.log |(discr F : ℝ)| ≤ auxDef_6428 d * (μ + 1) ∧ ∀ j, (∃ κ : L, κ ≠ 0 ∧ y j = κ • (f ∘ x j)) ∧
        logHeight (x j) ≤ logHeight (y j) ∧ logHeight (y j) ≤ d * logHeight (x j) := by
  let S : Set L := {z | ∃ j b b', z = y j b / y j b'}
  let F := IntermediateField.adjoin ℚ S
  have hF : finrank ℚ F ≤ finrank ℚ L := F.toSubmodule.finrank_le
  have aux_sym_6514 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hF' : (finrank ℚ F : ℝ) ≤ finrank ℚ L := by exact_mod_cast hF
  have hd' : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hd
  have compare : ∀ A a : ℝ, 0 ≤ A → 0 ≤ a → A / finrank ℚ L = a / finrank ℚ F → a ≤ A ∧ A ≤ d * a :=
    fun A a hA ha h => by
      rw [div_eq_div_iff (by linarith) (by linarith)] at h
      constructor
      · refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < finrank ℚ L by linarith)
        rw [← h]
        exact mul_le_mul_of_nonneg_left hF' hA
      · nlinarith [mul_le_mul_of_nonneg_left hd' ha]
  have hκ : ∀ j, ∃ κ : L, κ ≠ 0 ∧ ∀ b, y j b / κ ∈ S := fun j => by
    by_cases h : ∃ b, y j b ≠ 0
    · obtain ⟨b', hb⟩ := h
      exact ⟨_, hb, fun b => ⟨j, b, b', rfl⟩⟩
    · push Not at h
      exact ⟨1, one_ne_zero, fun b => ⟨j, b, b, by simp [h]⟩⟩
  choose κ aux_sym_6518 hκ using hκ
  refine ⟨F, inferInstance, inferInstance, algebraMap F L,
    fun j b => ⟨y j b / κ j, IntermediateField.subset_adjoin ℚ S (hκ j b)⟩, hF.trans hd,
    log_le_of_number_field_finrank_lem F (hF.trans hd) hμ fun φ ψ ne => ?_, fun j => ?_⟩
  · by_contra! h
    refine ne (IntermediateField.algHom_ext_of_eq_adjoin ℚ rfl fun z hz => h _ ?_)
    refine (compare _ _ (zero_le_logHeight₁ _) (zero_le_logHeight₁ _) (aux_sym_9224.aux_sym_4554.finrank_eq_of_ring_hom_lem_6 (algebraMap F L) _)).1.trans ?_
    obtain ⟨j, b, b', rfl⟩ := hz
    exact (Real.log_le_log (mulHeight₁_pos _) (aux_le_lem_8101 (y j) b b')).trans (hy j)
  · have e : y j = κ j • (algebraMap F L ∘ fun b =>
        (⟨y j b / κ j, IntermediateField.subset_adjoin ℚ S (hκ j b)⟩ : F)) :=
      funext fun b => (mul_div_cancel₀ _ (aux_sym_6518 j)).symm
    refine ⟨⟨κ j, aux_sym_6518 j, e⟩, compare _ _ (logHeight_nonneg _) (logHeight_nonneg _) ?_⟩
    rw [← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem (algebraMap F L)]
    conv_lhs => rw [e, logHeight_smul_eq_logHeight _ (aux_sym_6518 j)]
    rfl

end AuxNs4304
