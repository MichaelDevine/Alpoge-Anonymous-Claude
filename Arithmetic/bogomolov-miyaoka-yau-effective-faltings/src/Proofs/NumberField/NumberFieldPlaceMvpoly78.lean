import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlacePolyNeZero2
import Proofs.NumberField.NumberFieldPlaceMatrixLe24
import Proofs.General.AuxLeLemmas21

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479.aux_sym_340
open Fintype (card)

open AuxNs436 in
theorem aux_lem_6864 : auxDef_9504 := by
  intro h_step_13420 G G' hGG' hLP h_step_10585 g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have aux_sym_6653 : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := aux_sym_6653.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, h_step_50624⟩ := h_step_10585 g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at h_step_50624
  obtain ⟨n, hn, hV0⟩ := aux_lem_1838 u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI aux_sym_5289 => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold aux_decl_308 at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | h_step_14086
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.aux_le_lem_6 h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (h_step_14086.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨h_step_31521, aux_sym_9502, h_step_12924, h_step_44326⟩ := h_step_13420 F
  have aux_sym_8036 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have h_step_24673 : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine log_le_of_exp_lem_22 (by positivity) hB1 h_step_24673 ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (h_step_50624.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [aux_sym_5267]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (sum_le_lem_233 hD h_step_44326 fun w => ?_)) ?_
  ·
    obtain ⟨aux_sym_1930, hwr, h_step_48168, hlt⟩ := h_step_12924 w
    haveI := Fact.mk (h_step_31521 w).2
    have hwq : w (((h_step_31521 w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h_step_31521 w).2.one_lt)) aux_sym_1930.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, h_step_10759, h_step_779⟩ := h_step_50624.2 (h_step_31521 w)
    obtain ⟨c, hc1, aux_sym_514, hc3⟩ := h_step_779 w hwq (aux_sym_5289 w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have h_step_3798 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((h_step_31521 w : ℕ) : ℝ) ^ aux_sym_9502 w := by exact_mod_cast h_step_48168
    have aux_sym_1276 : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := AuxNs250.aux_le_lem_3261 hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (h_step_31521 w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have h_step_39170 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((h_step_31521 w : ℕ) : ℝ) ^ aux_sym_9502 w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_step_10759 a) _
    have e : V (aux_sym_5289 w) / x (aux_sym_5289 w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aux_sym_5289 w) / x (aux_sym_5289 w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (aux_sym_5289 w) / x (aux_sym_5289 w)) ≤ max 1 (w c * ((h_step_31521 w : ℕ) : ℝ) ^ aux_sym_9502 w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine AuxNs250.aux_lem_504 w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (aux_sym_1276 a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (AuxNs250.aux_lem_504 w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((h_step_31521 w : ℕ) : ℝ) ^ aux_sym_9502 w :=
              mul_le_mul (aux_sym_1276 a) (h_step_39170 a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact aux_lem_5742 _ (by positivity) hy (by positivity) hc1 hN1 h_step_3798 fun hp =>
      hlt c (aux_sym_514 (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have h_step_20824 : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.aux_sym_582 1 g
      have aux_sym_7356 : g * s ≤ G^[1 + 1] g := hG.aux_sym_351 g1 s1
      have aux_sym_7970 : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.aux_sym_582 _ g)
      have aux_sym_10728 : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.aux_sym_266 aux_sym_7356 aux_sym_7970
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have aux_sym_1116 : s + 1 ≤ G^[1 + 1 + 1] g := hG.aux_sym_266 s2 aux_sym_7970
      have aux_sym_7098 : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have aux_sym_9569 : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.aux_sym_32 aux_sym_10728 aux_sym_7098
      have aux_sym_412 : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up aux_sym_1116 (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.aux_sym_351 aux_sym_412 aux_sym_9569
      have aux_sym_1654 : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.aux_sym_582 _ g
      exact Lift.le hGG' (hG.aux_sym_351 aux_sym_1654 pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast h_step_20824
    have aux_sym_4595 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have h_step_27884 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have h_step_47213 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have aux_sym_4448 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have h_step_33835 : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul aux_sym_4448 h_step_47213 (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [aux_sym_4595, mul_add, h_step_27884]
    linarith

end aux_sym_5167.AuxNs436
