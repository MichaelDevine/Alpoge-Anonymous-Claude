module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.NumberField.NumberFieldPlaceMatrixLe25
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open NumberField Module Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs3447

namespace AuxNs3050

theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.aux_le_lem_55 hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.aux_sym_351 (h.aux_sym_266 hM h1) (h.up hN' (by norm_num))
  have h_step_31797 : n * ((M + 1) * N) ≤ G^[3] b := h.aux_sym_351 (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.aux_sym_351 hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.aux_sym_266 hfac h_step_31797
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.aux_sym_266 h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have aux_sym_1247 : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have aux_sym_2187 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left aux_sym_1247 aux_sym_1930, mul_le_mul_of_nonneg_left aux_sym_2187 aux_sym_1930]

open AuxNs3447 Classical in
theorem le_of_number_field_place_lem_14 (aux_sym_7738 : AuxNs5228) (rankOne : AuxNs4491) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (h_step_9950 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (h_step_29946 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (h_step_52772 : auxDef_7966 E Λ f m)
    (aux_sym_4200 : ∀ β k, AuxNs562 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    aux_sym_5167.V.aux_sym_5267 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨h_step_31521, aux_sym_8790, hw, hD⟩ := aux_sym_7738 F
  obtain ⟨h_step_5960, h_step_12109⟩ := h_step_52772
  simp only [AuxNs562] at aux_sym_4200
  have aux_sym_6395 : ∀ β, (ℓ β).det = c * j β := fun β => ((h_step_9950 β).2.2).symm
  have h_step_5008 : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [aux_sym_6395]
    exact mul_ne_zero hc (h_step_9950 β).1
  have aux_sym_6804 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport aux_sym_6804)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h_step_9950 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((h_step_9950 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold aux_sym_5167.V.aux_sym_5267
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra h_step_53232
    obtain ⟨_, _, hj⟩ := hout w h_step_53232
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := det_exp_le_of_place_lem n N M hΦ v (ℓ (a v)) m Λ h_step_5960 fun k => (aux_sym_4200 (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (h_step_5008 _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if h_step_31521 w ∉ E then aux_sym_8790 w * Real.log (h_step_31521 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have aux_sym_6589 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [aux_sym_6395, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (h_step_9950 _).1).ne']
      ring
    rw [aux_sym_6589]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨h_step_1284, aux_sym_1515, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, h_step_28124, hρ, hm⟩ := h_step_12109 (h_step_31521 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [aux_sym_6395, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (h_step_9950 _).1).ne']
      ring
    have h_step_12667 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu h_step_49614 h_step_49614
    · have key := det_ideal_le_of_place_lem rankOne n N hN w (h_step_31521 w) (aux_sym_8790 w) h_step_1284 aux_sym_1515 hnorm hlt E (h_step_29946 _) f hf m ρ h_step_28124 hρ hm
        (ℓ (b w)) (u (b w)) (h_step_5008 _) (fun k => (aux_sym_4200 (b w) k).2 w) _ h_step_12667 fun _ => rfl
      linarith [key.1 h_step_49614]
    · have key := det_ideal_le_of_place_lem rankOne n N hN w (h_step_31521 w) (aux_sym_8790 w) h_step_1284 aux_sym_1515 hnorm hlt E (h_step_29946 _) f hf m ρ h_step_28124 hρ hm
        (ℓ (b w)) (u (b w)) (h_step_5008 _) (fun k => (aux_sym_4200 (b w) k).2 w) _ h_step_12667 fun _ => rfl
      linarith [key.2 h_step_49614]
    · have key := det_ideal_le_of_place_lem rankOne n N hN w (h_step_31521 w) (aux_sym_8790 w) h_step_1284 aux_sym_1515 hnorm hlt E (h_step_29946 _) f hf m ρ h_step_28124 hρ hm
        (ℓ (b w)) (u (b w)) (h_step_5008 _) (fun k => (aux_sym_4200 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 h_step_49614]
    · have key := det_ideal_le_of_place_lem rankOne n N hN w (h_step_31521 w) (aux_sym_8790 w) h_step_1284 aux_sym_1515 hnorm hlt E (h_step_29946 _) f hf m ρ h_step_28124 hρ hm
        (ℓ (b w)) (u (b w)) (h_step_5008 _) (fun k => (aux_sym_4200 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 h_step_49614]
  · set S := hfin.toFinset
    have hpc := place_log_eq_zero_of_finset_lem c hc S fun w hw => (hout w hw).1
    have h_step_13302 := place_log_eq_zero_of_finset_lem (N : F) aux_sym_6804 S fun w hw => (hout w hw).2.1
    have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at h_step_13302
    rw [← Finset.sum_mul, h_step_5457] at h_step_13302
    have hD' := hD (S.filter fun w => h_step_31521 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if h_step_31521 w ∉ E then aux_sym_8790 w * Real.log (h_step_31521 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if h_step_31521 w ∉ E then aux_sym_8790 w * Real.log (h_step_31521 w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end AuxNs3050

open AuxNs3050 in
theorem aux_lem_29503 : auxDef_9692 := by
  intro aux_sym_7738 rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc h_step_9950 hf h_step_29946 h_step_52772 aux_sym_4200 a b
  refine (le_of_number_field_place_lem_14 aux_sym_7738 rankOne n N j u ℓ c f m E Λ hN hc h_step_9950 hf h_step_29946 h_step_52772 aux_sym_4200 a b).trans ?_
  have hC := aux_le_lem_15 hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end aux_sym_5167.V.AuxNs1934.aux_sym_340
