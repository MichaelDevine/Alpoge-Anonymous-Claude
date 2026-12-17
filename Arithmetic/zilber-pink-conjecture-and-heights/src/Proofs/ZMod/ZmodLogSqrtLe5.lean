module
public import Proofs.Metric.DistNnrealFinset23
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.ZmodDistSqrtLe6
public import Proofs.Finset.LogNnrealFinsetEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833.AuxNs1673
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem log_card_le_of_zmod_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → aux_sym_1797 → ZMod q)
    (hL : AuxNs2909 fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    aux_le_lem_9674 hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem card_le_of_zmod_log_lem {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → aux_sym_1797 → ZMod q)
    (hL : AuxNs2909 fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (log_card_le_of_zmod_lem_2 L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem finset_eq_zero_of_nnreal_lem {A : aux_sym_279} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).aux_sym_181 = 0) (hF : F.aux_sym_181 = 0) : (aux_sym_4518 Finset.univ S ⊞₂ t • F).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hF, mul_zero, add_zero]
  unfold aux_sym_4518
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_6440.aux_eq_lem_2289, hS i, ih, add_zero]

theorem sqrt_of_nnreal_lem (w : AuxNs1686) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (h_step_29535 : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (h_step_18726 : 0 ≤ z) (h_step_36618 : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (aux_sym_4352 : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.aux_sym_49 (r • aux_sym_9505 w.A.toAuxStruct53 Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have h_step_47719 : 0 ≤ K * z := mul_nonneg (by linarith) h_step_18726
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt h_step_47719
  have hM1 : 1 ≤ s + 1 := by linarith
  have h_step_30116 : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_44204 : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ aux_sym_9572
  have h_step_4630 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ h_step_44204
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos h_step_4630 hr0
  have h_step_995 : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := AuxNs1686.aux_sym_49.smul w (aux_lem_15272 w aux_sym_5944 hM1 hδr h_step_995 h_step_30116) r
  refine AuxNs1686.aux_sym_49.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK h_step_36618 h_step_18726 (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have h_step_12536 : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
    have h_step_54862 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) h_step_44204
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ h_step_54862 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem aux_le_lem_1798 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem le_of_finset_lem_146 {A : aux_sym_279} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    aux_sym_2804 (aux_sym_4518 s S) ≤ ∑ k ∈ s, aux_sym_2804 (S k) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_le_lem_1798 _ _).trans (add_le_add le_rfl ih)

theorem finset_le_of_sqrt_nnreal_lem {A : aux_sym_279} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, aux_sym_2804 (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : aux_sym_2804 F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (h_step_18726 : 0 ≤ z) (h_step_36618 : z ≤ T) (hT : 100 ≤ T) (aux_sym_4352 : (r : ℝ) ≤ 2 * T ^ 3)
    (h_step_47938 : (aux_sym_4518 Finset.univ S ⊞₂ (2 * r) • F).aux_sym_181 = 0) :
    aux_sym_2804 (aux_sym_4518 Finset.univ S ⊞₂ (2 * r) • F).aux_sym_2728 ≤ 10 * T ^ 4 * K := by
  rw [aux_eq_lem_9758 h_step_47938]
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hsum : ∑ k, aux_sym_2804 (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, aux_sym_2804 (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_step_39874 : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_step_2236 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 aux_sym_9572
  have hFn : aux_sym_2804 F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left h_step_36618 (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have aux_sym_9278 : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
  have aux_sym_2708 : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right aux_sym_9278 (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc aux_sym_2804 (aux_sym_4518 Finset.univ S ⊞₂ (2 * r) • F) ≤ aux_sym_2804 (aux_sym_4518 Finset.univ S) + aux_sym_2804 ((2 * r) • F) := aux_le_lem_1798 _ _
    _ = aux_sym_2804 (aux_sym_4518 Finset.univ S) + 2 * r * aux_sym_2804 F := by rw [aux_eq_lem_14871]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : aux_sym_2804 (aux_sym_4518 Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (le_of_finset_lem_146 _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * aux_sym_2804 F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (aux_sym_6881 _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end aux_sym_9833.AuxNs1673
