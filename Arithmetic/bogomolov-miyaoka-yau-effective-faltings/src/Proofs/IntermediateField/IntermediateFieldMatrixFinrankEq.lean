import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_4966

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_eq_lem_261 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem aux_sym_196 {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : aux_sym_3292 L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : aux_sym_3292 L t, 0 ≤ m * ψ b + aux_sym_6360 (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : aux_sym_3292 L t, 0 ≤ ψ b + aux_sym_6360 (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, aux_lem_27474] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + aux_sym_6360 (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end aux_sym_4966

theorem aux_sym_4966 : AuxNs3006 := by
  intro k L Ω _ _ _ t h ψ hψ h_step_47938
  classical
  have hM := k.aux_sym_5298 h
  obtain ⟨⟨N, hN⟩, aux_sym_8343⟩ := hψ
  obtain ⟨h_step_30410, π, h_step_52137, h_step_34945, h_step_29668, h_step_9190, -⟩ := hM.aux_sym_7738 N
  obtain ⟨s, hs⟩ := hM.finite N _ aux_sym_8343
  set S := s.image π with hS
  let aux_sym_9583 : aux_sym_9762 L N.1 → aux_sym_3292 L t := fun P => (h_step_52137 P).choose
  have h_step_29513 : ∀ P, π (aux_sym_9583 P) = P := fun P => (h_step_52137 P).choose_spec
  let c : aux_sym_9762 L N.1 → ℝ := fun P => ψ (aux_sym_9583 P) / (aux_sym_9583 P).aux_sym_303 N
  have h_step_20513 : ∀ b, ψ b = c (π b) * b.aux_sym_303 N := by
    intro b
    have hs' : aux_sym_3292.aux_sym_7859 N (aux_sym_9583 (π b)) b := (h_step_34945 _ _).1 (h_step_29513 _)
    have hu : (aux_sym_9583 (π b)).aux_sym_303 N = b.aux_sym_303 N := aux_sym_4966.aux_eq_lem_261 hs'
    have hpos := (hM.aux_sym_4795 N b).1
    have h_step_17533 : ψ (aux_sym_9583 (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, h_step_17533]
    field_simp
  have h_step_13127 : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (aux_sym_9583 P) with h0 | ⟨b', hb', h_step_44515⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← h_step_29513 P]
      exact (h_step_34945 _ _).2 fun a ha => (h_step_44515 a ha).symm
  let cf : aux_sym_9762 L N.1 →₀ ℝ := Finsupp.onFinset S c h_step_13127
  have h_step_21426 : aux_sym_181 ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.aux_sym_303 N := funext fun b => by
      rw [h_step_20513 b]
      rfl
    rw [e, (h_step_9190 cf).2, Finsupp.onFinset_sum h_step_13127 (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← h_step_21426] at h1
    exact absurd h_step_47938 (not_lt.2 h1)
  have : AuxNs699 L N.1 := h_step_30410
  obtain ⟨X⟩ := k.aux_lem_30523 (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((aux_sym_2928 L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have h_step_27702 : (aux_sym_2928 L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (aux_sym_2928 L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at h_step_27702
    linarith
  let D : AuxNs84 L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have aux_sym_8921 : (aux_sym_2928 L N.1 : ℤ) < D.aux_sym_377 := by
    have e : D.aux_sym_377 = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold AuxNs84.aux_sym_377
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((aux_sym_2928 L N.1 : ℤ) : ℝ) < (D.aux_sym_377 : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have h_step_10213 := k.aux_sym_5632.aux_sym_3234 L N.1 X D
  have hpos : 0 < finrank L (aux_sym_2217 L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (aux_sym_2217 L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (aux_sym_2217 L D) := by linarith
    exact_mod_cast h1
  have aux_sym_8036 : aux_sym_2217 L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  have h_step_14446 := (k.aux_sym_5632.aux_sym_3971 L N.1 D f).1 hf
  have h_step_9027 : (f : Ω) ≠ 0 := by exact_mod_cast aux_sym_706
  refine aux_sym_4966.aux_sym_196 hm0 h.closed ψ (f : Ω) h_step_9027 fun b => ?_
  rw [h_step_29668 b f, h_step_20513 b]
  have hu := (hM.aux_sym_4795 N b).1
  rcases h_step_14446 (π b) with h0 | hle
  · exact absurd h0 aux_sym_706
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.aux_sym_303 N) + ((π b).aux_sym_61 f : ℝ) * b.aux_sym_303 N =
        ((m : ℝ) * c (π b) + (π b).aux_sym_61 f) * b.aux_sym_303 N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).aux_sym_61 f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (h_step_13127 _ h')
      have h4 : (0 : ℝ) ≤ ((π b).aux_sym_61 f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end aux_sym_5167.AuxNs6225.AuxNs36
