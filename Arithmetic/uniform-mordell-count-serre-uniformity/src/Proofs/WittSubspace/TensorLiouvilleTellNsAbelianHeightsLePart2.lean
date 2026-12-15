module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.WittSubspace.TensorLiouvilleTellNsSumLe18
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open NumberField Module Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.MatrixLinearNs1388

namespace WittSubspaceNs498

theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.core_arithmetic_le_lem_62 hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.tensor_liouville_le_lem_8 (h.log_le_lem_14 hM h1) (h.up hN' (by norm_num))
  have h_step_hyp_36050 : n * ((M + 1) * N) ≤ G^[3] b := h.tensor_liouville_le_lem_8 (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.tensor_liouville_le_lem_8 hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.log_le_lem_14 hfac h_step_hyp_36050
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.log_le_lem_14 h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have sqrtNormIntegralDef : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have core_arithmetic_le_lem_1308 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left sqrtNormIntegralDef core_arithmetic_le_lem_1142, mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1142]

open MatrixLinearNs1388 Classical in
theorem log_height_sum_le_of_inf_place_fin_place_lem (card_le_lem_860 : WittSubspaceNs912) (rankOne : CombinatoricsGraphNs708) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (h_ne_zero_hyp_330 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (h_le_hyp_8370 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (h_step_hyp_59630 : IsPadicNormPadicValExpExistsPred E Λ f m)
    (matrix_linear_eq_lem_5150 : ∀ β k, ArtinGaloisNs134 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    Arithmetic2.V.infPlaceFinPlaceDef_4 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨h_step_hyp_35734, primeSpectrumIdealPrimeSpectrumDef_10, hw, hD⟩ := card_le_lem_860 F
  obtain ⟨h_mem_hyp_494, h_norm_mem_hyp_2⟩ := h_step_hyp_59630
  simp only [ArtinGaloisNs134] at matrix_linear_eq_lem_5150
  have diff_det_eq_of_matrix_lem_6 : ∀ β, (ℓ β).det = c * j β := fun β => ((h_ne_zero_hyp_330 β).2.2).symm
  have h_matrix_det_eq_zero_hyp : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [diff_det_eq_of_matrix_lem_6]
    exact mul_ne_zero hc (h_ne_zero_hyp_330 β).1
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport val_fld_4070)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h_ne_zero_hyp_330 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((h_ne_zero_hyp_330 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra h_step_hyp_60128
    obtain ⟨_, _, hj⟩ := hout w h_step_hyp_60128
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := det_exp_le_of_inf_place_matrix_lem n N M hΦ v (ℓ (a v)) m Λ h_mem_hyp_494 fun k => (matrix_linear_eq_lem_5150 (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (h_matrix_det_eq_zero_hyp _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have core_arithmetic_eq_lem_15176 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [diff_det_eq_of_matrix_lem_6, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (h_ne_zero_hyp_330 _).1).ne']
      ring
    rw [core_arithmetic_eq_lem_15176]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨h_lt_hyp_36, zmodDef_48, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, h_step_hyp_31890, hρ, hm⟩ := h_norm_mem_hyp_2 (h_step_hyp_35734 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [diff_det_eq_of_matrix_lem_6, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (h_ne_zero_hyp_330 _).1).ne']
      ring
    have h_deg_tot_deg_le_hyp : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu h_ne_zero_hyp_1862 h_ne_zero_hyp_1862
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) _ h_deg_tot_deg_le_hyp fun _ => rfl
      linarith [key.1 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) _ h_deg_tot_deg_le_hyp fun _ => rfl
      linarith [key.2 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 h_ne_zero_hyp_1862]
    · have key := witt_subspace_prop_of_fin_place_padic_norm_lem rankOne n N hN w (h_step_hyp_35734 w) (primeSpectrumIdealPrimeSpectrumDef_10 w) h_lt_hyp_36 zmodDef_48 hnorm hlt E (h_le_hyp_8370 _) f hf m ρ h_step_hyp_31890 hρ hm
        (ℓ (b w)) (u (b w)) (h_matrix_det_eq_zero_hyp _) (fun k => (matrix_linear_eq_lem_5150 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 h_ne_zero_hyp_1862]
  · set S := hfin.toFinset
    have hpc := inf_place_log_eq_zero_of_fin_place_lem c hc S fun w hw => (hout w hw).1
    have h_dvd_hyp_62 := inf_place_log_eq_zero_of_fin_place_lem (N : F) val_fld_4070 S fun w hw => (hout w hw).2.1
    have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at h_dvd_hyp_62
    rw [← Finset.sum_mul, h_step_hyp_6248] at h_dvd_hyp_62
    have hD' := hD (S.filter fun w => h_step_hyp_35734 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if h_step_hyp_35734 w ∉ E then primeSpectrumIdealPrimeSpectrumDef_10 w * Real.log (h_step_hyp_35734 w : ℕ) -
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

end WittSubspaceNs498

open WittSubspaceNs498 in
theorem witt_subspace_eq_lem_3164 : IsWittSubspaceEqPred1090 := by
  intro card_le_lem_860 rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc h_ne_zero_hyp_330 hf h_le_hyp_8370 h_step_hyp_59630 matrix_linear_eq_lem_5150 a b
  refine (log_height_sum_le_of_inf_place_fin_place_lem card_le_lem_860 rankOne n N j u ℓ c f m E Λ hN hc h_ne_zero_hyp_330 hf h_le_hyp_8370 h_step_hyp_59630 matrix_linear_eq_lem_5150 a b).trans ?_
  have hC := abelian_heights_le_lem_6 hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
