module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Finset.FinsetNeZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (∀ p : R.supp, ∀ b : Fin AuxStruct101.I,
        (R.L' p).AlgHomExpLogStruct AuxStruct101.a₀ (fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => R.S k.1) AuxStruct101.sc.n ⌈AuxStruct101.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun AuxStruct101 R hx p b => ?_⟩
  have h_step_23563 : 8 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have ha := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  have aux_sym_4735 : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have h_step_5704 := AuxStruct101.fld_1681
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
  have aux_sym_600 : 0 < R.aux_sym_3124 := div_pos hη (by linarith)
  have h_step_36428 : R.aux_sym_3124 ≤ AuxStruct101.η := div_le_self hη.le hM
  have h_step_40134 : R.aux_sym_3124 ≤ 1 / 10 := by linarith
  have h_step_43038 : AuxStruct101.x ≤ (R.q₀ : ℝ) := by
    have h1 : AuxStruct101.x ≤ AuxStruct101.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_4735
    exact h1.trans R.fld_986
  have aux_sym_2439 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have h_step_51966 : Real.log AuxStruct101.x ≤ R.auxDef_5804 := Real.log_le_log hx0 h_step_43038
  have hL2 : 2 ≤ R.auxDef_5804 := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ AuxStruct101.sc.T ^ c := one_le_pow₀ (by linarith [AuxStruct101.sc.aux_sym_5686])
  have hh : 1 ≤ AuxStruct101.h := hT.trans AuxStruct101.aux_sym_4392.fld_2143
  have ha₀ : 0 < AuxStruct101.a₀ := mul_pos (by linarith) hx0
  have hn : AuxStruct101.x ≤ (AuxStruct101.sc.n : ℝ) := by rw [AuxStruct101.aux_sym_4392.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≠ 0 →
      (AuxStruct101.start ν : ℝ) * AuxStruct101.η ≤ u ∧ u < AuxStruct101.start ν * AuxStruct101.η + β₀ ∧ ∃ j, AuxStruct101.ψ ν τ j ≠ 0 :=
    fun ν τ u h => FinsetNs.aux_ne_zero_lem_835 hη (fun j hj => AuxStruct101.ψ_zero ν τ j hj) h
  have h_step_50175 : ∀ ν τ u, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log AuxStruct101.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := AuxStruct101.aux_sym_10469 ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → AuxStruct101.aux_sym_7739 ν = AuxStruct101.aux_sym_7739 ν' →
      aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≠ 0 →
      aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν' τ j : ℝ)) (AuxStruct101.start ν') u ≠ 0 → False := by
    intro ν ν' τ u aux_sym_8036 hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨h_step_48525, h2', h_step_54981⟩ := hnm ν' τ u h'
    rcases AuxStruct101.aux_sym_6434 ν ν' aux_sym_8036 hb τ h3 h_step_54981 with hc | hc <;> linarith
  have h_step_37294 : ∀ b' τ u, 0 ≤ AuxStruct101.aux_sym_7528 b' τ u := by
    intro b' τ u; unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    exact Finset.sum_nonneg fun ν _ => FinsetNs.aux_le_lem_7000 _ _ _ _
  have h_step_52861 : ∀ b' τ u, ∃ m : ℕ, AuxStruct101.aux_sym_7528 b' τ u = m := by
    intro b' τ u; unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => FinsetNs.aux_eq_lem_5587 _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have h_step_30972 : ∀ b' τ u, AuxStruct101.aux_sym_7528 b' τ u ≤ AuxStruct101.sc.n := by
    intro b' τ u; unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    by_cases h : ∃ ν, AuxStruct101.aux_sym_7739 ν = b' ∧ aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≠ 0
    · obtain ⟨ν, h_step_37846, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [h_step_37846]) ?_]
      · have := AuxStruct101.num_le ν
        exact (FinsetNs.aux_le_lem_4524 (M := AuxStruct101.num ν) (fun j => AuxStruct101.fld_838 ν τ j) u).trans (by linarith)
      · intro ν' hν' aux_sym_8036; by_contra hc
        exact hnd ν' ν τ u aux_sym_8036 ((Finset.mem_filter.1 hν').2.trans h_step_37846.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have h_step_45944 : ∀ b' (i : ℕ) τ u, aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b') i τ u ≠ 0 →
      R.auxDef_5804 ≤ u ∧ u < 2 * R.auxDef_5804 := by
    intro b' i τ u h
    have hp : aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b') τ u ≠ 0 := by
      unfold aux_sym_4541 at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (aux_eq_zero_lem_1550 aux_sym_600 τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (aux_eq_zero_lem_1550 aux_sym_600 τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b') i τ u = 0 ∨
      aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b') i τ u = aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b') τ u := by
    intro b' i τ u; unfold aux_sym_4541; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact FinsetNs.aux_le_lem_7000 _ _ _ _
    | inr bi =>
      show 0 ≤ aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact aux_le_lem_9118 (h_step_30972 bi.1) τ u
  have h_step_20116 : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact FinsetNs.aux_eq_lem_5587 _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact aux_eq_lem_7814 (h_step_37294 bi.1) (h_step_30972 bi.1) (h_step_52861 bi.1) τ u
  have h_step_49971 : ∀ k τ u, R.S k τ u ≤ AuxStruct101.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := AuxStruct101.num_le ν
      exact (FinsetNs.aux_le_lem_4524 (M := AuxStruct101.num ν) (fun j => AuxStruct101.fld_838 ν τ j) u).trans (by linarith)
    | inr bi =>
      show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u ≤ AuxStruct101.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact aux_le_lem_3155 (h_step_37294 bi.1) τ u
  have h_step_45582 : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.auxDef_5804 := by
    intro k τ u h; cases k with
    | inl ν => have := h_step_50175 ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := h_step_45944 bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have h_step_12280 : ∀ k k' τ u, R.auxDef_8728 k = R.auxDef_8728 k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb aux_sym_8036
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => aux_sym_8036 (by rw [e])) hb h h'
      | inr bi' => have := h_step_50175 ν τ u h; have := (h_step_45944 bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := h_step_50175 ν' τ u h'; have := (h_step_45944 bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨aux_sym_8407, i⟩ := bi; obtain ⟨aux_sym_6691, i'⟩ := bi'
        have hb' : aux_sym_8407 = aux_sym_6691 := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => aux_sym_8036 (by rw [Fin.ext e])
        rcases aux_sym_6456 (η' := R.aux_sym_3124) (L := R.auxDef_5804) (n := AuxStruct101.sc.n) (F := AuxStruct101.aux_sym_7528 aux_sym_8407) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { fld_1948 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => h_step_20116 k.1 τ u
      sum_le := ?_
      aux_sym_9193 := fun k k' τ u aux_sym_8036 => h_step_12280 k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => aux_sym_8036 (Subtype.ext e))
      aux_sym_3054 := ?_
      supp := ?_
      aux_sym_2134 := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨aux_sym_5270, aux_sym_6142⟩ := h
      rw [Finset.sum_eq_single aux_sym_5270 (fun k _ aux_sym_8036 => (h_step_12280 k.1 aux_sym_5270.1 τ u (k.2.trans aux_sym_5270.2.symm)
        (fun e => aux_sym_8036 (Subtype.ext e))).resolve_right aux_sym_6142) (by simp)]
      exact h_step_49971 aux_sym_5270.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have aux_sym_7560 : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨AuxStruct101.start ν * AuxStruct101.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.fld_10
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, h_step_32225⟩ := log_le_lem_461 aux_sym_600 h_step_40134
      refine ⟨(((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_82 R.aux_sym_3124 : ℝ)) * R.aux_sym_3124,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_82 R.aux_sym_3124 : ℝ)) * R.aux_sym_3124 ∨
          (((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logDef_82 R.aux_sym_3124 : ℝ)) * R.aux_sym_3124 ≤ u →
          aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u = 0 := fun aux_sym_6589 =>
        aux_eq_zero_lem_736 aux_sym_600 h_step_40134 _ τ (by exact_mod_cast aux_sym_6589)
      have h' : ¬ _ := fun aux_sym_6589 => h (hz aux_sym_6589)
      push Not at h'
      have aux_sym_8526 : (((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logDef_82 R.aux_sym_3124 : ℝ)) * R.aux_sym_3124 =
          (((⌈R.auxDef_5804 / R.aux_sym_3124⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logDef_82 R.aux_sym_3124 : ℝ)) * R.aux_sym_3124 +
            R.aux_sym_3124 * (logDef_82 R.aux_sym_3124 : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := h_step_45582 k τ u h
    have hβ : (R.L' p).g.β = R.β := R.fld_551 p.1 p.2
    have h3 : Real.exp (3 * R.auxDef_5804) = (R.q₀ : ℝ) ^ 3 := by
      unfold AuxNs3715.auxDef_5804
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log aux_sym_2439]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show AuxStruct101.h * AuxStruct101.x / _ < AuxStruct101.h * AuxStruct101.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.exp_fld p.1 p.2
      have h_step_22516 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc AuxStruct101.a₀ * Real.exp (-u) ≤ AuxStruct101.a₀ := mul_le_of_le_one_right ha₀.le h_step_22516
        _ ≤ _ := by
          show AuxStruct101.h * AuxStruct101.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).aux_sym_7328 - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).fld_2823, R.fld_551 p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / AuxStruct101.η⌉₊ with hm
    have h_step_11881 : β₀ ≤ m * AuxStruct101.η := by
      have := Nat.le_ceil (β₀ / AuxStruct101.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => AuxStruct101.aux_sym_7739 ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((AuxStruct101.start ν : ℝ) + j) * AuxStruct101.η)) with hD
    set aux_sym_8373 : Finset ℤ := ((Finset.range (R.aux_decl_444 + 2)).image
        (fun j : ℕ => ⌈R.auxDef_5804 / R.aux_sym_3124⌉ + (j : ℤ) * (logDef_82 R.aux_sym_3124 : ℤ))) ∪ {⌊2 * R.auxDef_5804 / R.aux_sym_3124⌋} ∪
      D.biUnion (fun d => {⌊(d + R.auxDef_5804) / R.aux_sym_3124⌋ - 1, ⌊(d + R.auxDef_5804) / R.aux_sym_3124⌋, ⌊(d + R.auxDef_5804) / R.aux_sym_3124⌋ + 1})
      with aux_sym_10652
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → AuxStruct101.aux_sym_7528 b τ v = AuxStruct101.aux_sym_7528 b τ v' := by
      intro v v' h_step_51869 hd
      unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
      refine Finset.sum_congr rfl fun ν hν =>
        FinsetNs.eq_of_finset_lem_241 hη m h_step_11881 (fun j hj => AuxStruct101.ψ_zero ν τ j hj) h_step_51869 fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ aux_sym_8373.image (fun z : ℤ => (z : ℝ) * R.aux_sym_3124), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' h_step_51869 hs
      have h_step_33768 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ aux_sym_8373, (z : ℝ) * R.aux_sym_3124 < v ∨ v' < z * R.aux_sym_3124 := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : AuxStruct101.aux_sym_7739 ν = b := hk
        refine FinsetNs.eq_of_finset_lem_241 hη m h_step_11881 (fun j hj => AuxStruct101.ψ_zero ν τ j hj) h_step_51869 fun j hj => h_step_33768 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨aux_sym_8407, i⟩ := bi
        have hb1 : aux_sym_8407 = b := hk
        subst aux_sym_8407
        obtain ⟨hW, -⟩ := log_le_lem_461 aux_sym_600 h_step_40134
        have h_step_52757 : (0 : ℤ) < (logDef_82 R.aux_sym_3124 : ℤ) := by exact_mod_cast hW
        have h_step_14342 : (i : ℕ) < R.aux_decl_444 := i.2
        show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) i τ v = aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) i τ v'
        rw [FinsetNs.aux_eq_lem_7375, FinsetNs.aux_eq_lem_7375]
        refine FinsetNs.aux_eq_lem_11774 aux_sym_600 _ h_step_51869 fun z hz hz' => ?_
        obtain ⟨aux_sym_10234, hz2⟩ := FinsetNs.aux_le_lem_7920 aux_sym_600 hz hz'
        have hnot : z + 1 ∉ aux_sym_8373 := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.aux_decl_444 + 2 → ⌈R.auxDef_5804 / R.aux_sym_3124⌉ + (j : ℤ) * (logDef_82 R.aux_sym_3124 : ℤ) ∈ aux_sym_8373 :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.aux_sym_3124 - R.auxDef_5804 ∨ ((z : ℝ) + 2) * R.aux_sym_3124 - R.auxDef_5804 < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.auxDef_5804) / R.aux_sym_3124⌋ := Int.le_floor.2 (by rw [le_div_iff₀ aux_sym_600]; linarith)
          have aux_sym_5187 : ⌊(d + R.auxDef_5804) / R.aux_sym_3124⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ aux_sym_600]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have aux_sym_2568 : AuxStruct101.aux_sym_7528 b τ ((z : ℝ) * R.aux_sym_3124 - R.auxDef_5804) = AuxStruct101.aux_sym_7528 b τ (((z : ℝ) + 1) * R.aux_sym_3124 - R.auxDef_5804) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have aux_sym_4641 : AuxStruct101.aux_sym_7528 b τ (((z : ℝ) + 1) * R.aux_sym_3124 - R.auxDef_5804) =
            AuxStruct101.aux_sym_7528 b τ (((z : ℝ) + 2) * R.aux_sym_3124 - R.auxDef_5804) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine FinsetNs.aux_eq_lem_8532 aux_sym_600 h_step_52757 ?_ ?_ ?_ ?_ aux_sym_2568 aux_sym_4641
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ aux_sym_8373.image (fun z : ℤ => (z : ℝ) * R.aux_sym_3124), ?_, ?_⟩
    · have h_step_3241 : (D.card : ℝ) ≤ AuxStruct101.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => AuxStruct101.aux_sym_7739 ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := AuxStruct101.finset_card_fld b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => AuxStruct101.aux_sym_7739 ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ AuxStruct101.x * (m + 1) := by push_cast; gcongr
      have h_step_15146 : aux_sym_8373.card ≤ (R.aux_decl_444 + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have aux_sym_9897 : (D ∪ aux_sym_8373.image (fun z : ℤ => (z : ℝ) * R.aux_sym_3124)).card ≤ D.card + aux_sym_8373.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have h_step_4308 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.aux_decl_444 : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * AuxStruct101.x := by
        have h1 : (R.aux_decl_444 : ℝ) ≤ 3 * R.auxDef_5804 := aux_le_lem_7306 aux_sym_600 h_step_40134 hL2
        have h2 : R.auxDef_5804 ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log AuxStruct101.x := by
          unfold AuxNs3715.auxDef_5804
          have hq := R.fld_2985
          calc Real.log R.q₀ ≤ Real.log (2 * AuxStruct101.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log aux_sym_2439 hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log AuxStruct101.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 h_step_4308
        linarith
      have hcard : ((D ∪ aux_sym_8373.image (fun z : ℤ => (z : ℝ) * R.aux_sym_3124)).card : ℝ) ≤ AuxStruct101.x ^ (a + 3) :=
        (Nat.cast_le.2 aux_sym_9897).trans (FinsetNs.aux_le_lem_100 hx1 hxC h_step_4308 ha R.fld_707 R.fld_10 AuxStruct101.fld_2507 hη h_step_3241 hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end aux_sym_10207.AuxNs1279
