module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixSumZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix ComplexConjugate
open scoped MatrixGroups

namespace CombinatoricsGraphNs260

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ}

def combinatoricsGraphDef_186 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) : Subring ℂ where
  carrier := {z | ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, by simp, by rw [map_mul]; nlinarith [v.nonneg a, v.nonneg b]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, by simp, (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, by simp, by rwa [map_neg_eq_map]⟩

variable {p : ℕ} [Fact p.Prime]

theorem zmod_eq_lem_342 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

theorem zmod_eq_lem_1132 (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) * conj (ZMod.stdAddChar t : ℂ) = 1 := by
  rw [Complex.mul_conj', AddChar.norm_apply]; simp

theorem zmod_mem_lem_32 {z : ℂ} (hz : z ∈ matrixZmodPrimeDef p) : conj z ∈ matrixZmodPrimeDef p := by
  have hζ : conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) := by
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, zmod_eq_lem_342]
    calc conj (ZMod.stdAddChar (1 : ZMod p) : ℂ)
        = ((ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p)) *
            conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, zmod_eq_lem_1132, mul_one]
  have hle : matrixZmodPrimeDef p ≤ (matrixZmodPrimeDef p).comap (starRingEnd ℂ) := by
    unfold matrixZmodPrimeDef
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Subring.mem_comap, hζ]
    exact pow_mem (Subring.subset_closure (Set.mem_singleton _)) _
  exact hle hz

theorem combinatorics_graph_eq_of_matrix_zmod_lem_28 {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsMatrixZmodMatrixExistsPred2 ρ)
    (g : SL(2, ZMod p)) (x y : ZMod p) (hz : ρ g x y ≠ 0) :
    ρ g x y * conj (ρ g x y) = (p : ℂ)⁻¹ ∨ ρ g x y * conj (ρ g x y) = 1 := by
  have hU : ∑ y, ρ g x y * conj (ρ g x y) = 1 := by
    have := congrFun (congrFun (hρ.1 g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  by_cases hg : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hg
    right
    simp only [hc] at hU hz ⊢
    split_ifs at hz ⊢ with hy
    · simpa [hy, mul_mul_mul_comm, primeZmodZmodDef_2, zmod_eq_lem_1132] using hU
    · exact absurd rfl hz
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hg
    left
    simp only [hc, map_mul, mul_mul_mul_comm, primeZmodZmodDef_2, zmod_eq_lem_1132, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hU ⊢
    exact eq_inv_of_mul_eq_one_right hU

end CombinatoricsGraphNs260

open CombinatoricsGraphNs260 in
theorem combinatorics_graph_ne_zero_lem_438 : CombinatoricsGraphNs260 := by
  intro p _ ρ L v _ hρ core_arithmetic_eq_lem_15176 hζ h_step_hyp_45388 g x y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpL : v (p : L) = 1 := h_step_hyp_45388 _ (by simp)
  have h_step_hyp_42392 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ combinatoricsGraphDef_186 core_arithmetic_eq_lem_15176 := by
    set h_step_hyp_2214 : L := ⟨_, hζ⟩ with h_mem_hyp_3942
    refine ⟨h_step_hyp_2214, rfl, ?_⟩
    have h : h_step_hyp_2214 ^ p = 1 := Subtype.ext (by simpa [h_mem_hyp_3942] using zmod_eq_lem_342)
    have := congrArg v h
    rw [map_pow, v.map_one] at this
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).mp this).le
  have hint : matrixZmodPrimeDef p ≤ combinatoricsGraphDef_186 core_arithmetic_eq_lem_15176 := by
    unfold matrixZmodPrimeDef
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_step_hyp_42392)
  have entry : ∀ z : ℂ, (p : ℂ) ^ 2 * z ∈ matrixZmodPrimeDef p → ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1 := by
    intro z hz
    obtain ⟨a, ha, hva⟩ := hint hz
    refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
    · push_cast [ha]
      field_simp
    · rw [map_div₀, map_pow, hpL]
      simpa using hva
  obtain ⟨a, ha, hva⟩ := entry _ (hρ.2.1 g x y)
  refine ⟨a, ha, hva, fun hz => ?_⟩
  obtain ⟨b, hb, hvb⟩ := entry (conj (ρ g x y)) (by
    simpa using zmod_mem_lem_32 (hρ.2.1 g x y))
  have hab : v (a * b) = 1 := by
    rcases combinatorics_graph_eq_of_matrix_zmod_lem_28 hρ g x y hz with h | h
    · have : a * b = (p : L)⁻¹ := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_inv₀, hpL, inv_one]
    · have : a * b = 1 := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_one]
  rw [map_mul] at hab
  nlinarith [v.nonneg a, v.nonneg b]

end Arithmetic2.Variants.MatrixLinearNs12
