import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44

noncomputable section
namespace aux_sym_5167.aux_sym_7037.IntermediateFieldValuationNs59
open AuxNs6291 AuxNs5782 V.aux_sym_956
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def valuationNnrealDef_5 (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem eq_of_valuation_nnreal_lem_19 (b : Valuation Ω ℝ≥0) (a : Ω) : valuationNnrealDef_5 b a = (b a : ℝ) := rfl

theorem of_valuation_nnreal_lem_11 (b : Valuation Ω ℝ≥0) : IsNonarchimedean (valuationNnrealDef_5 b) := fun x y => by
  rw [eq_of_valuation_nnreal_lem_19, eq_of_valuation_nnreal_lem_19, eq_of_valuation_nnreal_lem_19]
  exact_mod_cast b.map_add x y

theorem aux_lt_lem_1339 (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def auxDef_1565 : AuxNs345 L t := ⟨⊥, inferInstance⟩

theorem alg_hom_le_lem_2 (b : aux_sym_3292 L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (aux_sym_9774 : GaloisFinrankAlgHomStruct L t)
include aux_sym_9774

theorem aux_lem_19603 {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) :
    aux_sym_181 (fun b => φ b + ψ b) = aux_sym_181 φ + aux_sym_181 ψ := aux_sym_9774.fld_1035.add φ ψ hφ hψ

theorem aux_sym_1080 (c : ℝ) {φ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) : aux_sym_181 (fun b => c * φ b) = c * aux_sym_181 φ :=
  aux_sym_9774.fld_1035.smul c φ hφ

theorem aux_le_lem_1525 {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) (h : ∀ b, φ b ≤ ψ b) :
    aux_sym_181 φ ≤ aux_sym_181 ψ := by
  have hn : AuxNs46 fun b => (-1 : ℝ) * φ b := aux_sym_9774.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : AuxNs46 fun b => ψ b + (-1 : ℝ) * φ b :=
    aux_sym_9774.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ aux_sym_181 fun b => ψ b + (-1 : ℝ) * φ b :=
    aux_sym_9774.fld_1035.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [aux_lem_19603 aux_sym_9774 hψ hn, aux_sym_1080 aux_sym_9774 (-1) hφ] at h1
  linarith

theorem aux_lt_lem_1130 {φ : aux_sym_3292 L t → ℝ} (hs : AuxNs46 φ) (h0 : ∀ b, 0 ≤ φ b) (aux_sym_3389 : aux_sym_3292 L t) (aux_sym_989 : 0 < φ aux_sym_3389) :
    0 < aux_sym_181 φ := by
  obtain ⟨⟨N, hN⟩, aux_sym_8854⟩ := hs
  obtain ⟨hu, -, -⟩ := aux_sym_9774.aux_sym_4795 N aux_sym_3389
  have hind : AuxNs46 fun b => if aux_sym_3292.aux_sym_7859 N aux_sym_3389 b then aux_sym_3389.aux_sym_303 N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : aux_sym_3292.aux_sym_7859 N aux_sym_3389 b ↔ aux_sym_3292.aux_sym_7859 N aux_sym_3389 b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := aux_sym_9774.off N aux_sym_3389
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have h_step_12597 := aux_sym_9774.fld_1035.place N aux_sym_3389
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ aux_sym_3389 / aux_sym_3389.aux_sym_303 N := div_pos aux_sym_989 hu
  have hle : ∀ b, φ aux_sym_3389 / aux_sym_3389.aux_sym_303 N * (if aux_sym_3292.aux_sym_7859 N aux_sym_3389 b then aux_sym_3389.aux_sym_303 N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN aux_sym_3389 b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have aux_sym_4595 : AuxNs46 fun b => φ aux_sym_3389 / aux_sym_3389.aux_sym_303 N * (if aux_sym_3292.aux_sym_7859 N aux_sym_3389 b then aux_sym_3389.aux_sym_303 N else 0) :=
    aux_sym_9774.map₂ (fun u _ => φ aux_sym_3389 / aux_sym_3389.aux_sym_303 N * u) _ _ (by simp) hind hind
  have hm := aux_le_lem_1525 aux_sym_9774 aux_sym_4595 ⟨⟨N, hN⟩, aux_sym_8854⟩ hle
  rw [aux_sym_1080 aux_sym_9774 _ hind, h_step_12597] at hm
  have : 0 < φ aux_sym_3389 / aux_sym_3389.aux_sym_303 N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem log_i_sup_lem {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    AuxNs46 fun b : aux_sym_3292 L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := aux_sym_9774.level auxDef_1565 (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have aux_sym_3246 : ∀ s : Finset (Fin r),
        AuxNs1717 fun b : aux_sym_3292 L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : AuxNs1717 fun b : aux_sym_3292 L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := aux_sym_9774.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := aux_sym_3246 Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, aux_sym_8999⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) aux_sym_8999] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem aux_lt_lem_1027 (aux_sym_5538 : AuxNs2638) (hB : AuxNs311 L t) : ∃ b : aux_sym_3292 L t, 1 < (b.1 t : ℝ) := by
  have aux_sym_2720 : Nonempty (aux_sym_3292 L t) := by
    obtain ⟨h_step_25907, π, hπ, -⟩ := aux_sym_9774.aux_sym_7738 (auxDef_1565 (L := L) (t := t))
    haveI := h_step_25907
    haveI : Infinite (aux_sym_9762 L (auxDef_1565 (L := L) (t := t)).1) := aux_sym_5538.fld_2430 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (aux_sym_9762 L (auxDef_1565 (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := aux_sym_2720
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold aux_sym_6360 at h
    linarith
  · have aux_sym_8036 : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨h_step_55321, h_step_47938⟩ := aux_sym_9774.product _ aux_sym_8036
    have hex : ∃ b' : aux_sym_3292 L t, aux_sym_6360 (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := aux_lt_lem_1130 aux_sym_9774 h_step_55321 hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold aux_sym_6360 at hb'
      linarith
    have h3 := alg_hom_le_lem_2 b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end IntermediateFieldValuationNs59

open AuxNs6291 IntermediateFieldValuationNs59 in
theorem aux_sym_10617 : auxDef_5535 := by
  intro aux_sym_5538 aux_sym_3033 h_step_40272 L Ω _ _ _ τ hB r n N x γ h_step_21010 hneg
  have aux_sym_9774 := aux_sym_3033.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, aux_sym_706, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := h_step_21010.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := h_step_21010.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have h_step_31128 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := log_i_sup_lem aux_sym_9774 (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := log_i_sup_lem aux_sym_9774 (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨aux_sym_9274, hmf⟩ := aux_sym_9774.product f aux_sym_706
  obtain ⟨h_step_26995, -⟩ := aux_sym_9774.product τ h_step_31128
  have hBf : AuxNs46 fun b : aux_sym_3292 L τ => (-1 : ℝ) * aux_sym_6360 (b.1 f) :=
    aux_sym_9774.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) aux_sym_9274 aux_sym_9274
  have hP : AuxNs46 fun b : aux_sym_3292 L τ => max 0 ((-1 : ℝ) * aux_sym_6360 (b.1 τ)) :=
    aux_sym_9774.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) h_step_26995 h_step_26995
  have h_step_14194 : aux_sym_181 (fun b : aux_sym_3292 L τ => (-1 : ℝ) * aux_sym_6360 (b.1 f)) = 0 := by
    rw [aux_sym_1080 aux_sym_9774 (-1) aux_sym_9274, hmf, mul_zero]
  have h_step_44034 : 0 < aux_sym_181 fun b : aux_sym_3292 L τ => max 0 ((-1 : ℝ) * aux_sym_6360 (b.1 τ)) := by
    obtain ⟨aux_sym_3389, aux_sym_989⟩ := aux_lt_lem_1027 aux_sym_9774 aux_sym_5538 hB
    refine aux_lt_lem_1130 aux_sym_9774 hP (fun b => le_max_left _ _) aux_sym_3389 ?_
    have : 0 < Real.log (aux_sym_3389.1 τ : ℝ) := Real.log_pos aux_sym_989
    refine lt_max_of_lt_right ?_
    unfold aux_sym_6360
    linarith
  have hfac : ∀ b : aux_sym_3292 L τ, valuationNnrealDef_5 b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [eq_of_valuation_nnreal_lem_19, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have aux_sym_2202 : ∀ b : aux_sym_3292 L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * aux_sym_6360 (b.1 f) + max 0 ((-1 : ℝ) * aux_sym_6360 (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have h_step_41466 : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (aux_lt_lem_1339 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have h_step_49122 : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (aux_lt_lem_1339 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have aux_sym_3877 : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at h_step_41466; simp at h_step_41466
    have h_step_37780 := aux_lt_lem_1339 b.1 aux_sym_706
    have h_step_28855 := aux_lt_lem_1339 b.1 h_step_31128
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h aux_sym_3877
      have hz : ∀ u, valuationNnrealDef_5 b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else aux_sym_23 r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [eq_of_valuation_nnreal_lem_19]
        split_ifs with hu
        · exact alg_hom_le_lem_2 b (γ (u / 2))
        · unfold aux_sym_23
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one h_step_41466]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (h_step_40272.le (valuationNnrealDef_5 b.1) hc hz).2 (of_valuation_nnreal_lem_11 b.1)
      rw [hfac, one_mul, eq_of_valuation_nnreal_lem_19, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos h_step_41466 n)] at this
    have aux_sym_5270 := key 0 (by norm_num)
    have aux_sym_5336 := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at aux_sym_5270 aux_sym_5336
    have aux_sym_7933 := Real.log_le_log (by positivity) aux_sym_5270
    have l1 := Real.log_le_log (by positivity) aux_sym_5336
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at aux_sym_7933
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold aux_sym_6360
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : AuxNs46 fun b : aux_sym_3292 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    aux_sym_9774.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := aux_sym_9774.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := aux_sym_9774.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : AuxNs46 fun b : aux_sym_3292 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    aux_sym_9774.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := aux_le_lem_1525 aux_sym_9774 h3 h4 aux_sym_2202
  rw [aux_lem_19603 aux_sym_9774 h2 hP, aux_lem_19603 aux_sym_9774 h1 hBf, aux_sym_1080 aux_sym_9774 _ hA, aux_sym_1080 aux_sym_9774 _ hC, h_step_14194] at hm
  show aux_sym_181 (fun b : aux_sym_3292 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    aux_sym_181 (fun b : aux_sym_3292 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * aux_sym_181 (fun b : aux_sym_3292 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * aux_sym_181 (fun b : aux_sym_3292 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end aux_sym_5167.aux_sym_7037
