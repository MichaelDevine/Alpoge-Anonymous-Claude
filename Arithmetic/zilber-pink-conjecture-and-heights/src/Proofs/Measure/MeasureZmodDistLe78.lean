module
public import Proofs.Measure.MeasureZmodDist67
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Proofs.Measure.MeasureZmodPrime178

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_4596 {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have aux_sym_4030 : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have aux_sym_5417 : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [aux_sym_4030]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have h_step_45035 : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [h_step_45035]; linarith

theorem aux_le_lem_2922 {S τ' h : ℝ} (hS : 100 ≤ S) (h_step_13602 : 0 ≤ τ') (hτ : τ' ≤ 5 * aux_sym_358 S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * aux_sym_406 τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have h_step_13458 : S = u⁻¹ := by rw [hu, inv_inv]
  have h_step_11749 : τ' ≤ 5 * u ^ 20 := by simpa [aux_sym_358, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_13602 h_step_11749 (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have h_step_7003 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul h_step_11749 hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [h_step_13458]; field_simp
  have h_step_14865 : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have h_step_8262 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : aux_sym_406 τ' h ≤ u ^ 6 / 4 := by
    rw [aux_sym_406, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * aux_sym_406 τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [h_step_13458]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.dist_log_le_of_zmod_lem (w : AuxNs1686) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α))
    {ϱ : ℝ} (h_step_2350 : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o)
    (h_step_42058 : AuxNs2909 fun o α => E' α o) {τ' : ℝ} (h_step_13602 : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, aux_sym_297 (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.aux_decl_413 P n a E) (w.aux_decl_413 P n a E') ≤ 4 * ϱ * Fintype.card σ * aux_sym_406 τ' (n * Real.log P) := by
  have hu := (aux_iff_lem_1763.1 hE).1
  have hu' := (aux_iff_lem_1763.1 h_step_42058).1
  have h_step_12338 : ∀ α, dist (w.aux_decl_194 P n (a α) (E α)) (w.aux_decl_194 P n (a α) (E' α)) ≤
      4 * ϱ * aux_sym_406 τ' (n * Real.log P) := by
    intro α
    have h_step_41078 : 0 ≤ ϱ := le_trans (a α 0 0).2 (h_step_2350 α 0 0)
    have aux_sym_6142 : 0 ≤ aux_sym_406 τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold AuxNs1686.aux_decl_194
    split_ifs with h7
    · rw [(Core.aux_lem_6748 _).dist_eq]
      have hm := aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le h_step_41078).2 (h_step_2350 α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ h_step_41078] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.aux_sym_352 (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := log_card_le_lem_33 hloc 0
      have hpr : (aux_sym_297 fun o => E α o - E' α o ≠ 0) = aux_sym_297 fun o => E α o ≠ E' α o :=
        aux_sym_1069.aux_eq_lem_4678 fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := aux_sym_1069.aux_sym_9130 (fun o => E α o ≠ E' α o)
      have h1 := aux_sym_1069.aux_sym_607 (fun o => E α o ≠ E' α o)
      have hb := aux_le_lem_4596 h0 h1
      have hr : (aux_sym_297 fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [aux_sym_406]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.aux_decl_413 P n a E) (w.aux_decl_413 P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.aux_decl_194 P n (a α) (E α)) (w.aux_decl_194 P n (a α) (E' α)) := dist_sum_le_of_finset_lem_2 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * aux_sym_406 τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => h_step_12338 α
    _ = 4 * ϱ * Fintype.card σ * aux_sym_406 τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem dist_log_le_lem_18 {K : Type} [Field K] (W : AuxStruct53 K) {Γ : Type} {Z Z' : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (h_step_13602 : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : aux_sym_297 (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ 2 * aux_sym_406 τ' (Real.log N) := by
  have hq : ∀ {A B : aux_sym_1797 → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → aux_sym_297 (fun o => A o ≠ B o) ≤ τ' →
      H (aux_sym_352 A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB h_step_35558 hAB
    have hf := log_le_lem_851 hA hB h_step_35558
    have h0 := aux_sym_1069.aux_sym_9130 (fun o => A o ≠ B o)
    have h1 := aux_sym_1069.aux_sym_607 (fun o => A o ≠ B o)
    have hb := aux_le_lem_4596 h0 h1
    have hr : (aux_sym_297 fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (aux_sym_352 Z' Z) = H (aux_sym_352 Z Z') := by
    apply le_antisymm
    · exact aux_le_lem_9674 (aux_sym_5944.aux_sym_352 hZ') fun ω ω' h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact aux_le_lem_9674 (hZ'.aux_sym_352 aux_sym_5944) fun ω ω' h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq aux_sym_5944 hZ' hN hτ
  have hτ' : aux_sym_297 (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [aux_sym_1069.aux_eq_lem_4678 fun o => ne_comm]; exact hτ
  have h2 := hq hZ' aux_sym_5944 hN' hτ'
  rw [hswap] at h2
  calc dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ √(H (aux_sym_352 Z Z') - H Z') + √(H (aux_sym_352 Z Z') - H Z) := dist_le_lem_249 aux_sym_5944 hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * aux_sym_406 τ' (Real.log N) := by rw [aux_sym_406]; ring

end aux_sym_9833
