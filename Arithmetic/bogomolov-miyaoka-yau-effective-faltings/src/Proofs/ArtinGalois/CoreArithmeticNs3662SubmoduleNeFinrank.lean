import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField
open scoped NNReal

namespace ArtinGaloisNs2002

theorem submodule_ne_of_finrank_sum_lem {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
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

theorem log_eq_zero_lem_36 {x : ℝ≥0} (hx : x ≠ 0) (h : matrixLinearDef_900 x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [matrixLinearDef_900] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end ArtinGaloisNs2002

theorem artin_galois_eq_lem_7728 : IsArtinGaloisEqPred1492 := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb CoreArithmeticNs172.IsWittSubspaceLePred2 {a₁, a₂}
  obtain ⟨h_mem_hyp_2336, π, -, -, h_step_hyp_30152⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have IsConvexMeasureExistsPred82 := (c.val_fld_6160 L N.1 x₁ hx₁).union (c.val_fld_6160 L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := ArtinGaloisNs2002.submodule_ne_of_finrank_sum_lem IsConvexMeasureExistsPred82.toFinset (fun P => P.nat_deg_exists_lem x₁) (fun P => P.nat_deg_exists_lem x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.tensor_liouville_prop_lem_2 N := (hU L Ω t hb N b).1
  have e₁ : matrixLinearDef_900 (b.1 a₁) = (π b).nat_deg_exists_lem x₁ * b.tensor_liouville_prop_lem_2 N := h_step_hyp_30152 b x₁
  have e₂ : matrixLinearDef_900 (b.1 a₂) = (π b).nat_deg_exists_lem x₂ * b.tensor_liouville_prop_lem_2 N := h_step_hyp_30152 b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : matrixLinearDef_900 (b.1 (a₁ * a₂ ^ n)) = matrixLinearDef_900 (b.1 a₁) + n * matrixLinearDef_900 (b.1 a₂) := by
    rw [map_mul, map_pow, artin_galois_le_lem_1172 v₁ (pow_ne_zero _ v₂), card_eq_lem_550]
  rw [hb1, matrix_linear_eq_zero_lem_146, e₁, e₂] at e
  have hr : (((π b).nat_deg_exists_lem x₁ + n * (π b).nat_deg_exists_lem x₂ : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).nat_deg_exists_lem x₁ + n * (π b).nat_deg_exists_lem x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ IsConvexMeasureExistsPred82.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : matrixLinearDef_900 (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : matrixLinearDef_900 (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (ArtinGaloisNs2002.log_eq_zero_lem_36 v₁ l₁), hq b (ArtinGaloisNs2002.log_eq_zero_lem_36 v₂ l₂)⟩

end Arithmetic2.CoreArithmeticNs3662
