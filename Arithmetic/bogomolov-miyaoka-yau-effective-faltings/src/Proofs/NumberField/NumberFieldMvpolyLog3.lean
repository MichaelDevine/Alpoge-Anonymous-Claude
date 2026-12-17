import Proofs.NumberField.NumberFieldPlaceMvpolyEq25

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open AuxNs5823 in
theorem aux_lem_1532 : AuxNs5823 := by
  intro _ h_step_11312 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 aux_sym_3241 aux_sym_8999
  classical
  set L : ℝ := Real.log q with h_step_47527
  have aux_sym_1386 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) aux_sym_1386
  have h_step_11388 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h_step_17757 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast aux_sym_8999
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have h_step_52682 : L ≤ i * L := by nlinarith
  have h_step_14488 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨h_step_43856, -, hM, hU, -⟩ := H.small
  obtain ⟨h_step_47578, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have h_step_23455 : H.U ≠ 0 := H.ne.2.1
  have aux_sym_6910 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_step_48562 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have h_step_45329 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_4305 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := aux_sym_6910 f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h_step_8206 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have h_step_21233 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_step_2971 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have aux_sym_2065 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_step_51025 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_step_52888 : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have h_step_11187 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast aux_sym_6910 f
  have h_step_51000 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set aux_sym_1384 : ℕ := ⌈aux_sym_2211 H.U / L⌉₊ with h_step_4754
  have h_step_20737 : aux_sym_2211 H.U ≤ aux_sym_1384 * L := by
    have := Nat.le_ceil (aux_sym_2211 H.U / L)
    rwa [div_le_iff₀ hL] at this
  have h_step_29714 : (aux_sym_1384 : ℝ) * L ≤ aux_sym_2211 H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (AuxNs5823.aux_le_lem_8466 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with h_step_51532
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [h_step_51532]; push_cast; ring
  have h_step_54337 : (0 : ℝ) ≤ c.θ := by linarith
  have aux_sym_2568 : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left h_step_14488 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have aux_sym_4641 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_step_21233 h_step_54337; linarith
  have aux_sym_9959 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_step_8206 h_step_54337; linarith
  have aux_sym_6735 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right aux_sym_2065 h_step_54337; linarith
  obtain ⟨m', h_step_10953, h_step_6493⟩ := h_step_11312 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 h_step_23455) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with h_step_28129
  have hS : aux_sym_2211 (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExpDef F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := AuxNs5823.aux_le_lem_1580 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right h_step_51000 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have h_step_35753 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have h_step_22463 : ∀ f, aux_sym_2211 (β * H.y f) ≤ e0 * L := fun f => by have := h_step_6493 f; linarith
  have h_step_51616 : aux_sym_1384 ≤ e0 := by
    have h : (aux_sym_1384 : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨aux_sym_2105, B, h_step_23509, h_step_37854, hB⟩ := H.solve β
  have aux_sym_2075 : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using aux_sym_2075
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with h_step_54923
  have h_step_4854 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (h_step_4305 f)]; push_cast; ring
  have h_step_14050 : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [h_step_54923]; push_cast [Nat.cast_sub h_step_4854]; ring
  have h_step_24759 : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_step_4305 f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have h_step_304 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_step_4305 f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 aux_sym_1384 L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, aux_sym_2105]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![aux_sym_1384, i, e0 - aux_sym_1384, eT - aux_sym_1384]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - aux_sym_1384
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have aux_sym_6534 : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have aux_sym_10412 : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have h_step_51333 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have aux_sym_10539 : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have h_step_8557 : Y (.inr (.inl 3)) = aux_sym_2105 := by rw [hY]; rfl
  have aux_sym_3417 : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have aux_sym_7015 : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have aux_sym_3551 : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have aux_sym_3994 : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have h_step_8063 : e (.inr (.inl 0)) = aux_sym_1384 := by rw [he]; rfl
  have aux_sym_8077 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - aux_sym_1384 := by rw [he]; rfl
  have h_step_21876 : e (.inr (.inl 3)) = eT - aux_sym_1384 := by rw [he]; rfl
  have aux_sym_5223 : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have aux_sym_7699 : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - aux_sym_1384 := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨aux_sym_6534 l, aux_sym_3994 l⟩, aux_sym_10412, h_step_51333, aux_sym_8077, fun f ψ => ⟨aux_sym_7699 f ψ, fun h => by rw [aux_sym_3551, if_pos h]⟩, ?_, ?_⟩
  ·
    have h_step_14401 : c.θ ≤ i * L + L := by linarith only [aux_sym_3241]
    have h_step_22962 : aux_sym_1384 ≤ eT := by rw [h_step_54923]; exact h_step_51616.trans (Nat.le_add_right _ _)
    have aux_sym_9303 : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, h_step_11388]
    have h_step_33225 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right h_step_2971 hL.le
    have h_step_945 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right h_step_8206 hL.le; linarith
    have h_step_1623 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left aux_sym_9303 (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h_step_15873 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_step_4762 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_step_48896 : (0 : ℝ) ≤ aux_sym_1384 * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_step_28357 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_step_4092 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_step_2955 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_step_2540 : aux_sym_2211 (0 : 𝓞 F) = 0 := by unfold aux_sym_2211; simp [house]
    have h_step_21186 : auxDef_11231 n (0 : 𝓞 F) := by simpa using h_step_47578 0
    have h_step_46089 : aux_sym_2211 H.U ≤ e0 * L := by linarith only [hU, aux_sym_4641, aux_sym_6735, h_step_54337, h_step_35753]
    have h_step_8588 : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) h_step_54337
    have h_step_20843 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) h_step_15873
      rw [h_step_14050, he0]; linarith only [h1, h_step_28357, h_step_4092, hi1, aux_sym_4641, aux_sym_6735, h_step_54337]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [aux_sym_6534, aux_sym_3994]
      obtain ⟨-, hwk, hzf, h_step_8231⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 h_step_15873 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right h_step_51025 h_step_54337
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_14401 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, aux_sym_6735, h_step_54337]
      · linarith only [h_step_8231, h3, h4, h_step_1623, h_step_945, h_step_33225, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [aux_sym_10412, h_step_8063]
        refine ⟨by rw [hU']; exact h_step_47578 U', by linarith only [h_step_29714, hU, h_step_52682, hi1, aux_sym_4641, aux_sym_6735, h_step_54337],
          by linarith only [h_step_20737, h_step_33225, hL]⟩
      · rw [h_step_51333, aux_sym_8077]
        refine ⟨by rw [hM']; exact h_step_47578 M', by linarith only [hi1, aux_sym_6735, h_step_54337], by linarith only [hM, h_step_14401, h_step_33225, hL]⟩
      · rw [aux_sym_10539, em]
        have hN : aux_sym_2211 ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := log_le_lem_300 h2 h1
          rw [Real.log_pow, ← h_step_47527] at this
          exact this
        have h_step_18296 : aux_sym_2211 β ≤ e0 * L := by linarith
        have h_step_1791 : aux_sym_2211 (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [h_step_28129]; ring
          rw [this]
          exact log_le_lem_213 h_step_4762 h_step_18296 hN
        have hm := aux_le_lem_9845 (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - aux_sym_2211 H.U) H.place.1 h_step_23455 (by linarith only [h_step_46089, h_step_11388]) (by rw [sub_add_cancel]; exact h_step_1791)
        have aux_sym_7610 : ((e0 - aux_sym_1384 : ℕ) : ℝ) = e0 - aux_sym_1384 := Nat.cast_sub h_step_51616
        refine ⟨by rw [mul_comm]; exact h_step_47578 m', ?_, ?_⟩ <;> rw [aux_sym_7610]
        · linarith only [he0, h_step_28357, h_step_48896, aux_sym_6735, h_step_54337]
        · linarith only [hm, h_step_29714, h_step_17757, hL2, h_step_33225, hL]
      · rw [h_step_8557, h_step_21876]
        obtain ⟨h_step_40204, h_step_43276⟩ := h_step_37854
        have hsum : aux_sym_2105 * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, h_step_23509]; ring
        have aux_sym_989 : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg h_step_4762 (mul_nonneg (by positivity) h_step_54337)
        have h_step_12338 : ∀ f ∈ (Finset.univ : Finset Φ),
            aux_sym_2211 (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (h_step_11187 f) h_step_54337
          refine log_le_lem_213 aux_sym_989 ?_ ?_
          · have t1 := AuxNs5823.aux_le_lem_1580 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := AuxNs5823.aux_le_lem_1580 (β * H.y f) (aeval c.z (c.Λ f))
            have aux_sym_9222 := h_step_22463 f
            linarith only [t1, t2, aux_sym_9222, hl, hlt, hM]
          · have t1 := AuxNs5823.aux_le_lem_1580 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, h_step_46089]
        have h_step_34883 := card_sum_le_lem_12 Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) aux_sym_989) h_step_12338
        rw [← hsum, Finset.card_univ] at h_step_34883
        have h_step_47768 : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, h_step_51000]
        have h_step_55529 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := aux_le_lem_9845 (x := aux_sym_2105) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - aux_sym_2211 H.U)
          H.place.1 h_step_23455 (by linarith only [h_step_55529, h_step_11388, h_step_46089, h_step_8588]) (by linarith only [h_step_34883])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_14401 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) h_step_15873
        have h_step_14040 : ((eT - aux_sym_1384 : ℕ) : ℝ) = eT - aux_sym_1384 := Nat.cast_sub h_step_22962
        refine ⟨by rw [h_step_43276]; exact h_step_47578 _, ?_, ?_⟩ <;> rw [h_step_14040]
        · linarith only [h_step_20843, h_step_48896, aux_sym_6735, h_step_54337]
        · linarith only [hA, h_step_14050, h_step_29714, hP1, hP2, h_step_47768, hKL, h_step_17757, hL2, h_step_1623, h_step_945, h_step_33225, hL, h_step_11388]
    ·
      rw [aux_sym_3417, aux_sym_5223]
      obtain ⟨y'', h_step_23510⟩ := hy' f
      have hGf := hG f
      have h_step_28050 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_step_15873
      have h_step_38913 : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have h_step_53596 : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_step_15873
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_step_15873
        rw [hGf]; linarith only [h_step_4092, h_step_53596, hli]
      refine ⟨by rw [h_step_23510, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_step_47578 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_step_38913, h_step_28357, he0, aux_sym_4641, aux_sym_6735, h_step_54337]
      · have h_step_23073 := h_step_22463 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_step_23073, h_step_28050, h_step_33225, hL]
    ·
      rw [aux_sym_7015, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have h_step_12468 := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_step_304 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have aux_sym_10106 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact h_step_47578 _, ?_, ?_⟩
      · linarith only [h5, h_step_20843, aux_sym_6735, h_step_54337]
      · linarith only [h_step_12468, aux_sym_10106, hU, h_step_35753, aux_sym_4641, aux_sym_6735, h_step_54337, h_step_33225, hL]
    ·
      rw [aux_sym_3551, aux_sym_7699]
      have aux_sym_2099 : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (h_step_4305 f), Nat.sub_sub]; ring
      have aux_sym_9176 : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := h_step_11187 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, h_step_52888, hK2, h_step_8206]
      have aux_sym_9197 : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at aux_sym_2099 ⊢; linarith only [t1, t2, aux_sym_2099]
      have aux_sym_10764 : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul aux_sym_9197 hi1 h_step_15873 (by positivity)
      have h_step_7899 := mul_nonneg aux_sym_9176 h_step_15873
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_step_53620 : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have h_step_12338 := H.term f ψ h
        obtain ⟨y'', h_step_23510⟩ := hy' f
        have h_step_25950 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left h_step_53620]
        rw [h_step_25950] at hcast aux_sym_9176 aux_sym_9197 aux_sym_10764 h_step_7899
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left h_step_14401 aux_sym_9176
          have t2 := mul_le_mul_of_nonneg_right aux_sym_9197 hL.le
          linarith only [t1, t2]
        refine ⟨by rw [h_step_23510, mul_assoc]; exact h_step_47578 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [aux_sym_10764, aux_sym_4641, aux_sym_9959, aux_sym_6735, h_step_54337]
        · linarith only [h_step_12338, hP, h_step_945, h_step_33225, hL]
      · refine ⟨h_step_21186, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [aux_sym_10764, aux_sym_4641, aux_sym_9959, aux_sym_6735, h_step_54337]
        · rw [h_step_2540]; linarith only [h_step_7899, h_step_33225, hL]
    ·
      rw [vA, eA]
      have aux_sym_2099 : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : aux_sym_1384 ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (h_step_51616.trans (h_step_304 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - aux_sym_1384 : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - aux_sym_1384 * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_step_304 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at aux_sym_2099 ⊢; exact mul_le_mul aux_sym_2099 hi1 h_step_15873 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_step_15873
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have aux_sym_10106 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_step_53620 : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have h_step_29442 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : aux_sym_2211 (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + aux_sym_2211 H.U := by
          rw [h_step_29442]
          have t1 := AuxNs5823.aux_le_lem_1580 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have aux_sym_9222 := hμ.2
          linarith only [t1, t2, aux_sym_9222]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right h_step_53620 h_step_54337
        have hA := aux_le_lem_9845 H.place.1 h_step_23455 (add_nonneg h_step_54337 (mul_nonneg (Nat.cast_nonneg _) h_step_54337)) hl
        refine ⟨h_step_47578 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_step_48896, h_step_20843, aux_sym_4641, aux_sym_9959, aux_sym_6735, h_step_54337]
        · linarith only [hA, aux_sym_10106, h4, h_step_29714, hU, h_step_35753, hmt, aux_sym_4641, aux_sym_9959, aux_sym_6735, h_step_54337, h_step_17757, hL2, h_step_33225, hL]
      · refine ⟨h_step_21186, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_step_48896, h_step_20843, aux_sym_4641, aux_sym_9959, aux_sym_6735, h_step_54337]
        · rw [h_step_2540]; linarith only [aux_sym_10106, h4, h_step_29714, hU, h_step_35753, aux_sym_4641, aux_sym_6735, h_step_54337, h_step_33225, hL]
  ·
    have aux_sym_2439 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have aux_sym_874 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, aux_sym_6534, aux_sym_3994]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => aeval_eq_of_mvpoly_lem_33 _ _ _ _ _ (c.lead f).1.2.2.1
    have h_step_22962 : aux_sym_1384 ≤ eT := by rw [h_step_54923]; exact h_step_51616.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [mvpolyFinsetSumDef_13]
      rw [aeval_rename, aux_sym_874, aeval_eq_of_mvpoly_lem_33 c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [mvpolyFinsetSumDef_13, map_sub, map_mul, map_sum, aeval_X, aeval_rename, aux_sym_874, hΛ]
      simp only [h_step_51333, aux_sym_8077, aux_sym_3417, aux_sym_5223, h_step_8557, h_step_21876, aux_sym_10412, h_step_8063, aux_sym_7015, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := h_step_4305 f; omega
        rw [h_step_54923, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [aux_eq_lem_13224 _ _ rfl, aux_eq_lem_13224 _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [aux_eq_lem_13224 _ _ (Nat.sub_add_cancel (h_step_24759 f))]; push_cast; ring
      have aux_sym_9222 : (aux_sym_2105 : F) / (q : F) ^ (eT - aux_sym_1384) * ((H.U : F) / (q : F) ^ aux_sym_1384) = ((aux_sym_2105 * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [aux_eq_lem_13224 _ _ (Nat.sub_add_cancel h_step_22962)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, aux_sym_9222]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - aux_sym_2105 * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, h_step_23509]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [mvpolyFinsetSumDef_13, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_step_53620 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, aux_sym_874,
          aeval_eq_of_mvpoly_lem_33 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [aux_sym_10539, em, aux_sym_10412, h_step_8063, aux_sym_3551, aux_sym_7699, aux_sym_3417, aux_sym_5223, if_pos h, min_eq_left h_step_53620]
        have h_step_17675 : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [aux_eq_lem_13224 _ _ (Nat.sub_add_cancel h_step_51616), aux_eq_lem_13224 _ _ h_step_17675, pow_add]
        rw [h_step_28129]
        field_simp
        push_cast
        ring
      · simp only [mvpolyFinsetSumDef_13, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [mvpolyFinsetSumDef_13, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_step_53620 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, aux_sym_874, aeval_eq_of_mvpoly_lem_33 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [aux_sym_7015, eB, vA, eA, if_pos h, aux_sym_10412, h_step_8063, min_eq_left h_step_53620]
        have hle : aux_sym_1384 ≤ eT - c.lam f * i + c.mu f ψ * i := (h_step_51616.trans (h_step_304 f)).trans (Nat.le_add_right _ _)
        rw [aux_eq_lem_13224 _ _ rfl, aux_eq_lem_13224 _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [mvpolyFinsetSumDef_13, if_neg h, map_zero]

end aux_sym_5167.Flat
