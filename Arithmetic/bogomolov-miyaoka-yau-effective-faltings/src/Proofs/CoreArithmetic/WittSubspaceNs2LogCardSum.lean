import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22
import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace CoreArithmeticNs3712

theorem log_card_sum_le_lem_2 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → ArtinGaloisStruct462)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem core_arithmetic_eq_lem_4456 {s : ℕ} (b u : Fin s → ArtinGaloisStruct462) (c : ArtinGaloisStruct462) (π : Fin s × Fin s) :
    convex_measure_le_lem_54 b (fun i => c * u i) π = c * convex_measure_le_lem_54 b u π := by
  unfold convex_measure_le_lem_54; ring

theorem artin_galois_eq_lem_7522 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) {s : ℕ} (b u : Fin s → ArtinGaloisStruct462) (c : ArtinGaloisStruct462)
    (η : K) : mvpoly_poly_eq_lem_28 X b (fun i => c * u i) η = c * mvpoly_poly_eq_lem_28 X b u η := by
  unfold mvpoly_poly_eq_lem_28; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem core_arithmetic_eq_lem_258 {s : ℕ} (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (b : Fin s → ArtinGaloisStruct462) (hb : Function.Injective b) (w : Fin s → ArtinGaloisStruct462)
    (p : ArtinGaloisStruct462) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (convex_measure_le_lem_54 b w (i, j) - convex_measure_le_lem_54 b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (convex_measure_le_lem_54 b (fun t => p * w t) (i, j) - convex_measure_le_lem_54 b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [core_arithmetic_eq_lem_4456, core_arithmetic_eq_lem_4456, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end CoreArithmeticNs3712

theorem core_arithmetic_eq_lem_3212 : CoreArithmeticNs3712 := by
  intro V hPL h_step_hyp_37434 val_fld_4704 hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u h_step_hyp_50658 G q v β l hP hM hn₀ hn₁ hA core_arithmetic_eq_lem_15176 hq hlq h_mem_hyp_3442 hG
  have h_ne_zero_hyp_1262 : ∀ x, v x = (β x : ℝ) := fun x => congrFun core_arithmetic_eq_lem_15176 x
  have hna : IsNonarchimedean v := hA.1
  have mvpoly_poly_ideal_exists_lem_42 : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have h_step_hyp_6870 : β (up q) < 1 := by
    have := (hA.val_lt_of_irred_lem q).2 hlq
    rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have nat_deg_lt_fld_2 : P.π l ≠ 0 := fun h => by
    have := P.nat_deg_exists_lem_2 l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero nat_deg_lt_fld_2 hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have core_arithmetic_le_lem_4802 := hM.fin v hna (P.p l) (P.prime l) (hA.witt_subspace_lt_lem_6 (P.lt l))
  have h_sum_hyp_356 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero core_arithmetic_le_lem_4802
  have hsub : ∀ φ ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact val_fld_4704 K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ h_step_hyp_6870 hG φ (by rw [← core_arithmetic_eq_lem_15176]; exact hφ)
  refine ⟨mvpoly_poly_ideal_exists_lem_42, fun w hw => ?_, fun η' val_fld_128 a => ?_⟩
  · rw [core_arithmetic_eq_lem_15176]; exact hG.sum_ne_zero_of_abs_lem w hw
  · rw [Real.exp_log hB]
    have h_step_hyp_33804 := (hsub _ val_fld_128).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA h_mem_hyp_3442 η' val_fld_128
    obtain ⟨ξ, hξ⟩ := (V.val_fld_3316 ArtinGaloisStruct462 K X s b hP.branch).1 (u a)
    rw [← hξ _ h_step_hyp_33804, map_sum]
    refine CoreArithmeticNs3712.log_card_sum_le_lem_2 v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨h_le_hyp_668, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ h_le_hyp_668]
    obtain ⟨d, hd⟩ := h_step_hyp_37434 F K n C X s N b (u a) hP (fun γ i j h => hM.zmod_eq_lem_226 γ i j h a) (q' i) h_le_hyp_668 (hq' i).1.2
    have hlt := V.val_fld_940 ArtinGaloisStruct462 K X s b hP.branch β (q' i) h_le_hyp_668 (fun t => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a t) hgs
      (fun π => by
        rw [CoreArithmeticNs3712.core_arithmetic_eq_lem_4456]
        have := h_sum_hyp_356.2 a π
        rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := CoreArithmeticNs3712.core_arithmetic_eq_lem_258 v b hP.points.inj (u a) _ (core_arithmetic_le_lem_4802.ratio a) i' j l'
          (by rw [h_ne_zero_hyp_1262, h_ne_zero_hyp_1262]; exact_mod_cast h)
        rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this)
    rw [CoreArithmeticNs3712.artin_galois_eq_lem_7522, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : ArtinGaloisStruct462) * up d) < 1 := by rw [h_ne_zero_hyp_1262]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : ArtinGaloisStruct462) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have core_arithmetic_eq_lem_3242 : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.val_iff_lem _ _).2 (P.top l _ ((hA.val_lt_of_irred_lem _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 core_arithmetic_eq_lem_3242 (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end Arithmetic2.Parshin.WittSubspaceNs2
