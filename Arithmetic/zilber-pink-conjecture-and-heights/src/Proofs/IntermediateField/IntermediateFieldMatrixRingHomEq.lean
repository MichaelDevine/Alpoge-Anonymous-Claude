import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

namespace aux_sym_9078

open Complex Matrix

variable {g : ℕ}

private lemma complex_eq_lem_681 (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma aux_eq_lem_6143 {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma aux_mem_lem_2269 {M : ℕ} (hM : 0 < M) : aux_sym_9820 M ∈ F.aux_sym_4014 := by
  show aux_sym_9820 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : aux_sym_9820 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold aux_sym_9820 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma aux_lem_19395 : Countable F.aux_sym_4014 := by
  have : (F.aux_sym_4014 : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma mem_of_complex_lem_140 {x : ℂ} (hx : IsAlgebraic F.aux_sym_4014 x) : x ∈ F.aux_sym_4014 := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end aux_sym_9078

theorem aux_sym_9078.AuxNs2023.aux_lem_8857 : aux_sym_9078.auxDef_6878 → aux_sym_9078.complexSumDef_75 → aux_sym_9078.AuxNs4347 → aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.aux_sym_8380 := by
  intro h_step_43050 h_step_16515 h_step_10707 h_step_8643 g M hM h_step_20753
  have key : ∀ σ : ℂ ≃+* ℂ, σ (aux_sym_9078.aux_sym_9820 M) = aux_sym_9078.aux_sym_9820 M → ∀ p ∈ aux_sym_9078.aux_sym_5808 g, ∃ p' u, aux_sym_9078.AuxNs1714 σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (aux_sym_9078.aux_sym_9136 M p c) = κ * aux_sym_9078.aux_sym_9136 M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, aux_sym_1068, k, hu, hk⟩ := h_step_20753 σ p hp
    refine ⟨p', u, aux_sym_1068, ?_⟩
    obtain ⟨n, rfl⟩ := aux_sym_9078.aux_eq_lem_6143 hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, aux_sym_6589⟩ := aux_sym_1068.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : aux_sym_9078.aux_sym_6975 g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : aux_sym_9078.aux_sym_6975 g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := aux_sym_6589 M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (h_step_16515 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, aux_sym_9078.complex_eq_lem_681, one_mul] at h2
    rw [hy, hw] at h1
    unfold aux_sym_9078.aux_sym_9136
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, aux_sym_1068, κ, hκ, aux_sym_6589⟩ := key σ hσ p hp
    refine ⟨p', u, aux_sym_1068, hp, aux_sym_1068.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [aux_sym_6589 c, hκ]
  · have hE := aux_sym_9078.aux_lem_19395
    refine aux_sym_9078.mem_of_complex_lem_140 ((h_step_8643 aux_sym_9078.F.aux_sym_4014 hE).2.1 _ ?_)
    refine ((h_step_43050 g).1.image fun q => aux_sym_9078.aux_sym_177 M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, aux_sym_1068, κ, hκ, aux_sym_6589⟩ := key σ (hσ _ (aux_sym_9078.aux_mem_lem_2269 hM)) p hp.1
    refine ⟨p', h_step_10707 g σ p p' u aux_sym_1068 hp, ?_⟩
    simp only [aux_sym_9078.aux_sym_177, map_div₀, aux_sym_6589]
    rw [mul_div_mul_left _ _ hκ]
