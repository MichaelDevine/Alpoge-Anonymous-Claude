import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.NumberField.NumberFieldPlaceMvpolyEq25
import Proofs.NumberField.NumberFieldPlaceMvpolyLe57

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module

namespace AuxNs6216

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_3703 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_lem_7552 : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem aux_le_lem_5669 (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end AuxNs6216

open AuxNs6216 AuxNs5823 in
theorem aux_lem_12734 : AuxNs6216 := by
  intro h_step_18674 h_step_14043 h_step_11312 h_step_49374 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, aux_sym_6822, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨h_step_43856, h_step_48275, -, -, -⟩ := H.small
  obtain ⟨h_step_47578, -, -, hy'⟩ := H.flat
  have h_step_36501 : H.Δ ≠ 0 := H.ne.1
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by linarith
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg aux_sym_1538
  have h_step_30612 : 0 ≤ numberFieldFinrankLogDef_102 F := aux_le_lem_3703
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h_step_55034 : 40 * (1 + Real.log (finrank ℚ F)) ≤ numberFieldFinrankLogDef_47 n F := by
    unfold numberFieldFinrankLogDef_47
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have h_step_54337 : 0 ≤ c.θ := by linarith
  have h_step_38588 : 32 * (aux_sym_2211 H.Δ + Real.log (3 * finrankExpDef F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_2065 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have h_step_43799 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_19385 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right aux_sym_2065 h_step_54337
  have h_step_11388 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h_step_29234 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have aux_sym_6910 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_step_45329 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_48562 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have h_step_4305 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := aux_sym_6910 f; omega
  have hz : ∀ m : Fin 2, aux_sym_2211 (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, aux_sym_7333, h_step_43959, hM3, h_step_9721, hst⟩ := h_step_49374 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ h_step_36501 (hz 0) (hz 1)
    h_step_38588 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at h_step_9721 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := h_step_9721 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have h_step_9234 : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (h_step_9721 v)
    rw [Real.log_exp, Real.log_mul aux_sym_6653.ne' hpos.ne'] at h1
    linarith
  have h_step_33088 : c.θ - 9 - Real.log (finrank ℚ F) ≤ aux_sym_4393 a := by
    have hs := AuxNs571.place_log_eq_lem_2 a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_9234 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle aux_sym_6653
  have h_step_6378 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (aux_le_lem_5669 _ _ j).trans ?_
    have h0 := (exp_le_lem_274 (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (exp_le_lem_274 (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have h_step_4609 : aux_sym_2211 a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp h_step_54337)
    refine (log_le_lem_300 hB h_step_6378).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) aux_sym_6653.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) h_step_36501
  obtain ⟨m, h_step_10953, h_step_6493⟩ := h_step_11312 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at h_step_10953 h_step_6493
  have h_step_45916 : β ≠ 0 := by
    intro h0
    apply aux_lem_7552 (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have h_step_31883 : aux_sym_2211 (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := log_le_lem_300 (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have h_step_34892 : aux_sym_2211 (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExpDef F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have aux_sym_8407 := aux_le_lem_1580 (((2 : ℤ) : 𝓞 F)) H.Δ
    have aux_sym_6691 : aux_sym_2211 H.Δ + Real.log (3 * finrankExpDef F) ≤ c.θ / 32 := by linarith
    have aux_sym_5404 : aux_sym_2211 (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + aux_sym_2211 H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add aux_sym_5404 hcard) le_rfl) ?_
    linarith
  have h_step_22463 : aux_sym_2211 β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := h_step_10953.trans h_step_34892
  have h_step_33291 : ∀ f, aux_sym_2211 (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (h_step_6493 f).trans h_step_34892
  have h_step_34243 : auxDef_11231 n β := by
    have hF := h_step_18674 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (h_step_47578 _)).1
  have h_step_54246 : auxDef_11231 n a := by
    have hF := h_step_18674 (𝓞 F) n
    have h_step_18726 := (hwl (x 0)).2.2.1
    have aux_sym_10234 := (hwl (x 1)).2.2.1
    have hj1 : auxDef_11231 n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ h_step_18726 (hF.2.1 _ _ hj1 aux_sym_10234).2.2).1
  refine ⟨j, a, M, β, hj, ha0, aux_sym_7333, h_step_45916, by linarith, by linarith, by linarith [aux_sym_349.aux_le_lem_8466 M], by linarith, ?_⟩
  intro q i hq hi1 aux_sym_3241 aux_sym_8999
  obtain ⟨Y', e', h_step_8591, hU, h_step_48145, h_step_29685, h_step_10042, h_step_31804, h_step_49645⟩ := h_step_14043 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 aux_sym_3241 aux_sym_8999
  have h_step_50685 : ∀ l, Y' (.inl l) = c.z l := fun l => (h_step_8591 l).1
  have h_step_43410 : ∀ l, e' (.inl l) = c.w l * i := fun l => (h_step_8591 l).2
  set L : ℝ := Real.log q with h_step_47527
  have aux_sym_1386 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) aux_sym_1386
  have h_step_33162 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast aux_sym_8999
  have h_step_52682 : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have h_step_14401 : c.θ ≤ i * L + L := by linarith
  have h_step_30036 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right aux_sym_2065 hL.le
  have h_step_38744 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right h_step_43799 hL.le
  have h_step_2396 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_14401 (by positivity)
  have h_step_34400 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have h_step_1594 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have h_step_42920 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have h_step_23650 : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have h_step_269 : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have h_step_22091 : 2 * (h : ℝ) ≤ i := by exact_mod_cast h_step_23650
  have h_step_19987 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h_step_269
  have h_step_25456 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right h_step_22091 hL.le; linarith
  have h_step_10299 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right h_step_19987 hL.le; linarith
  have h_step_12906 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have h_step_33088 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have h_step_7190 : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have aux_sym_4271 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [h_step_33088]; linarith)).trans_eq (Real.exp_log h_step_7190)
  obtain ⟨s, t, h_step_22188, h_step_16715, hNM, hls, hlt⟩ := hst _ aux_sym_4271
  rw [h_step_33088] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : auxDef_3233 ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : auxDef_3233 ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have aux_sym_2231 : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have aux_sym_4233 : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have aux_sym_3879 : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have h_step_51333 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have h_step_20860 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have aux_sym_3417 : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have aux_sym_5086 : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have aux_sym_10896 : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have aux_sym_4847 : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have aux_sym_4369 : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have aux_sym_8077 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have aux_sym_5223 : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have h_step_16393 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      aux_sym_2211 X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        aux_sym_2211 X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have aux_sym_1112 := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← h_step_47527]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := h_step_4305 f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have aux_sym_4200 : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := h_step_4305 f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [aux_sym_2231]; exact h_step_50685 l, by rw [aux_sym_5086]; exact h_step_43410 l⟩, by rw [aux_sym_2231]; exact hU,
    ⟨by rw [aux_sym_2231]; exact h_step_48145, by rw [aux_sym_5086]; exact h_step_29685⟩, fun f ψ => by rw [aux_sym_5086]; exact (h_step_10042 f ψ).1, ⟨va, aux_sym_10896⟩,
    ⟨h_step_51333, by rw [aux_sym_8077, hh]⟩, fun f => ⟨aux_sym_3417 f, aux_sym_5223 f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [aux_sym_2231, aux_sym_5086]
      obtain ⟨h1, h2, h3⟩ := h_step_31804 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, aux_sym_10896]
        refine ⟨h_step_54246, by linarith, by linarith⟩
      ·
        rw [aux_sym_4233, aux_sym_4847]
        obtain ⟨s', hs'⟩ := h_step_22188
        refine ⟨by rw [hs']; exact h_step_47578 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [aux_sym_3879, aux_sym_4369]
        obtain ⟨t', ht'⟩ := h_step_16715
        refine ⟨by rw [ht']; exact h_step_47578 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [h_step_51333, aux_sym_8077]
        obtain ⟨M', hM'⟩ := h_step_43959
        refine ⟨by rw [hM']; exact h_step_47578 M', by linarith, by linarith⟩
      ·
        rw [h_step_20860, eβ]
        exact ⟨h_step_34243, h_step_16393 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) h_step_22463⟩
    ·
      rw [aux_sym_3417, aux_sym_5223]
      obtain ⟨y'', h_step_23510⟩ := hy' f
      refine ⟨by rw [h_step_23510, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_step_47578 _,
        h_step_16393 _ _ (hef f).1 (hef f).2 (h_step_33291 f)⟩
  ·
    have aux_sym_2439 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have aux_sym_874 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, aux_sym_2231, aux_sym_5086]
    have h_step_10847 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, aux_sym_2231, aux_sym_5086, h_step_50685, h_step_43410]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [mvpolyFinsetDef_4]
      rw [aeval_rename, aux_sym_874]
      exact h_step_49645 r
    ·
      simp only [mvpolyFinsetDef_4, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, aux_sym_10896, aux_sym_2231, aux_sym_5086, h_step_50685, h_step_43410, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [mvpolyFinsetDef_4, map_sub, map_mul, aeval_X]
      simp only [h_step_51333, aux_sym_8077, aux_sym_4233, aux_sym_4847, va, aux_sym_10896, aux_sym_3879, aux_sym_4369, aux_sym_2231, aux_sym_5086, h_step_50685, h_step_43410, hw 1, one_mul]
      rw [aux_eq_lem_13224 _ _ (show 6 * i + i = 7 * i by ring),
        aux_eq_lem_13224 _ _ (show 6 * i + i = 7 * i by ring)]
      have aux_sym_5406 : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [aux_sym_5406]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ aux_sym_2439)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [mvpolyFinsetDef_4]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have h_step_53620 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, h_step_10847, aeval_eq_of_mvpoly_lem_33 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [h_step_20860, eβ, aux_sym_2231, aux_sym_5086, (h_step_10042 f ψ).2 hψ, (h_step_10042 f ψ).1, aux_sym_3417, aux_sym_5223, min_eq_left h_step_53620]
        rw [aux_eq_lem_13224 _ _ rfl, aux_eq_lem_13224 _ _ (aux_sym_4200 f ψ)]
        push_cast
        ring
      · simp

end aux_sym_5167.Flat
