import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField
open scoped NNReal

namespace IntermediateFieldValuationNs44

theorem aux_lem_1838 {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
    (h : ∀ i ∈ S, o₁ i ≠ 0 ∨ o₂ i ≠ 0) : ∃ n : ℕ, ∀ i ∈ S, o₁ i + n * o₂ i ≠ 0 := by
  refine ⟨1 + ∑ j ∈ S, (o₁ j).natAbs, fun i hi he => ?_⟩
  have hle : (o₁ i).natAbs ≤ ∑ j ∈ S, (o₁ j).natAbs :=
    Finset.single_le_sum (f := fun j => (o₁ j).natAbs) (fun j _ => Nat.zero_le _) hi
  by_cases h2 : o₂ i = 0
  · rw [h2, mul_zero, add_zero] at he
    exact (h i hi).elim (· he) (· h2)
  · have h1 : o₁ i = -((1 + ∑ j ∈ S, (o₁ j).natAbs : ℕ) * o₂ i) := eq_neg_of_add_eq_zero_left he
    have habs : (o₁ i).natAbs = (1 + ∑ j ∈ S, (o₁ j).natAbs) * (o₂ i).natAbs := by
      rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 1 ≤ (o₂ i).natAbs := Int.natAbs_pos.mpr h2
    have hm := Nat.mul_le_mul_left (1 + ∑ j ∈ S, (o₁ j).natAbs) hpos
    rw [mul_one] at hm
    omega

theorem eq_of_nnreal_lem_369 {x : ℝ≥0} (hx : x ≠ 0) (h : aux_sym_6360 x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [aux_sym_6360] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end IntermediateFieldValuationNs44

theorem aux_lem_24684 : auxDef_9680 := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb AuxNs345.aux_decl_417 {a₁, a₂}
  obtain ⟨h_step_30410, π, -, -, h_step_26621⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have aux_sym_5944 := (c.fld_2726 L N.1 x₁ hx₁).union (c.fld_2726 L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := IntermediateFieldValuationNs44.aux_lem_1838 aux_sym_5944.toFinset (fun P => P.aux_sym_61 x₁) (fun P => P.aux_sym_61 x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.aux_sym_303 N := (hU L Ω t hb N b).1
  have e₁ : aux_sym_6360 (b.1 a₁) = (π b).aux_sym_61 x₁ * b.aux_sym_303 N := h_step_26621 b x₁
  have e₂ : aux_sym_6360 (b.1 a₂) = (π b).aux_sym_61 x₂ * b.aux_sym_303 N := h_step_26621 b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : aux_sym_6360 (b.1 (a₁ * a₂ ^ n)) = aux_sym_6360 (b.1 a₁) + n * aux_sym_6360 (b.1 a₂) := by
    rw [map_mul, map_pow, aux_lem_10854 v₁ (pow_ne_zero _ v₂), aux_lem_27474]
  rw [hb1, aux_sym_1385, e₁, e₂] at e
  have hr : (((π b).aux_sym_61 x₁ + n * (π b).aux_sym_61 x₂ : ℤ) : ℝ) * b.aux_sym_303 N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).aux_sym_61 x₁ + n * (π b).aux_sym_61 x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ aux_sym_5944.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : aux_sym_6360 (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : aux_sym_6360 (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (IntermediateFieldValuationNs44.eq_of_nnreal_lem_369 v₁ l₁), hq b (IntermediateFieldValuationNs44.eq_of_nnreal_lem_369 v₂ l₂)⟩

end aux_sym_5167.AuxNs6291
