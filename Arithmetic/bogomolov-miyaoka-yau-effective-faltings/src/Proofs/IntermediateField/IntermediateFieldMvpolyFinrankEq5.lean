import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs2896

theorem aux_eq_lem_261 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : AuxNs345 L t}
    {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') : b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end AuxNs2896

theorem AuxNs2896 : auxDef_1706 := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, h_step_7740⟩ := hφ
  obtain ⟨h_step_25907, π, hπ, h_step_29775, h_step_26621, h_step_47938, -⟩ := hM.aux_sym_7738 N
  have := h_step_25907
  obtain ⟨s, hs⟩ := hM.finite N _ h_step_7740
  let h_step_40457 : aux_sym_9762 L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.aux_sym_303 N
  have h_step_9358 : ∀ b, h_step_40457 (π b) * b.aux_sym_303 N = φ b := by
    intro b
    have h_step_44515 : aux_sym_3292.aux_sym_7859 N (hπ (π b)).choose b := (h_step_29775 _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.aux_sym_4795 N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.aux_sym_303 N * b.aux_sym_303 N = φ b
    rw [hN _ _ h_step_44515, AuxNs2896.aux_eq_lem_261 h_step_44515]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, h_step_40457 P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := h_step_9358 b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.aux_sym_4795 N b).1.ne'
    rcases hs b with h | ⟨b', hb', h_step_44515⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((h_step_29775 b b').2 h_step_44515).symm⟩
  let ψ : aux_sym_9762 L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) h_step_40457 hsupp
  have hψ : ∀ P, ψ P = h_step_40457 P := fun P => Finsupp.onFinset_apply
  have h_step_29361 : φ = fun b => ψ (π b) * b.aux_sym_303 N := by
    funext b
    rw [hψ, h_step_9358]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [h_step_29361, (h_step_47938 ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * aux_sym_2928 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have aux_sym_1930 : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * aux_sym_2928 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * aux_sym_2928 L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let aux_sym_4167 : aux_sym_9762 L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have h_step_42583 : ∀ P, aux_sym_4167 P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : AuxNs84 L N.1 := Finsupp.onFinset ψ.support aux_sym_4167 h_step_42583
  have hE : ∀ P, E P = aux_sym_4167 P := fun P => Finsupp.onFinset_apply
  have aux_sym_8921 : 2 * (aux_sym_2928 L N.1 : ℤ) < E.aux_sym_377 := by
    have h1 : E.aux_sym_377 = ∑ P ∈ ψ.support, aux_sym_4167 P := by
      unfold AuxNs84.aux_sym_377
      exact Finsupp.onFinset_sum h_step_42583 (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (aux_sym_4167 P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [aux_sym_4167]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (aux_sym_2928 L N.1 : ℝ)) < ((∑ P ∈ ψ.support, aux_sym_4167 P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.fld_1690 L N.1 E (by omega)
  have h_step_47541 : 0 < Module.finrank L (aux_sym_2217 L E) := by omega
  have := Module.nontrivial_of_finrank_pos h_step_47541
  obtain ⟨⟨f, h_step_1990⟩, aux_sym_706⟩ := exists_ne (0 : aux_sym_2217 L E)
  have h_step_14599 : f ≠ 0 := fun h => aux_sym_706 (Subtype.ext h)
  have aux_sym_1561 := (hC.aux_sym_3971 L N.1 E f).1 h_step_1990
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) aux_sym_1930
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply h_step_14599
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow aux_sym_1930.ne']
    exact_mod_cast h0
  · have hl : aux_sym_6360 (b.1 ((f : N.1) : Ω)) = (π b).aux_sym_61 f * b.aux_sym_303 N := h_step_26621 b f
    have hp : aux_sym_6360 (b.1 (a ^ n)) = n * aux_sym_6360 (b.1 a) := by rw [map_pow, aux_lem_27474]
    rw [ha, hl] at hp
    rcases aux_sym_1561 (π b) with h | h
    · exact absurd h h_step_14599
    rw [hE] at h
    have hfl : (aux_sym_4167 (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.aux_sym_4795 N b).1
    have h_step_17733 : φ b = ψ (π b) * b.aux_sym_303 N := by rw [hψ, h_step_9358]
    have h' : ((-(aux_sym_4167 (π b)) : ℤ) : ℝ) ≤ ((π b).aux_sym_61 f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast aux_sym_1930
    have hk : -(n : ℝ) * φ b ≤ n * aux_sym_6360 (b.1 a) := by
      rw [← hp, h_step_17733]
      nlinarith
    nlinarith

end aux_sym_5167.AuxNs6225.AuxNs4727
