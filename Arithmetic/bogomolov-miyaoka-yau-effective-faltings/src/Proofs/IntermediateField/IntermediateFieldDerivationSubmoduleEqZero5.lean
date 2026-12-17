import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

namespace AuxNs4931

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem aux_sym_210 (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold aux_sym_9762.aux_sym_61
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold aux_sym_9762.localRingDef_6
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem aux_lem_29044 (hc : AuxNs2638) [AuxNs699 k F] [CharZero k] (P : aux_sym_9762 k F) (z f : F)
    (D : Derivation k F F) (hz : P.aux_sym_61 z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.aux_sym_61 f ≠ 0) (hf : f ≠ 0) : P.aux_sym_61 (D f) = P.aux_sym_61 f - 1 := by
  have h1 : P.aux_sym_61 (1 : F) = 0 := by simpa using hc.fld_124 k F P 1 one_ne_zero
  have hc1 : P.aux_decl_4 z 0 1 = 1 :=
    (hc.fld_1145 k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have aux_sym_2511 := (hc.fld_264 k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at aux_sym_2511
  have aux_sym_8976 : ∀ i < P.aux_sym_61 f - 1, P.aux_decl_4 z i (D f) = 0 := by
    intro i hi
    rw [aux_sym_2511 i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.aux_decl_4 z (P.aux_sym_61 f - 1) (D f) ≠ 0 := by
    rw [aux_sym_2511, show P.aux_sym_61 f - 1 + 1 - P.aux_sym_61 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.aux_sym_61 f - 1 - 0 + 1 = P.aux_sym_61 f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.fld_1823 k F P z f hz hf).2
  obtain ⟨hlt, aux_sym_8036⟩ := hc.fld_1823 k F P z (D f) hz hDf
  rcases lt_trichotomy (P.aux_sym_61 (D f)) (P.aux_sym_61 f - 1) with h | h | h
  · exact absurd (aux_sym_8976 _ h) aux_sym_8036
  · exact h
  · exact absurd (hlt _ h) htop

theorem aux_eq_lem_2852 (hc : AuxNs2638) [AuxNs699 k F] [CharZero k] (X : Frame k F) (P : aux_sym_9762 k F) (f : F)
    (hf : X.D f = 1) (hn : P.aux_sym_61 f ≠ 0) : X.K P = P.aux_sym_61 f - 1 := by
  obtain ⟨z, hz⟩ := hc.fld_1474 k F P
  have aux_sym_1439 : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, aux_sym_210] at hz
      exact zero_ne_one hz
    · rw [hc.fld_124 k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.aux_sym_4124 k F z aux_sym_1439
  have aux_sym_8200 : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.fld_949 k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.aux_sym_7194 k F P _ _ (left_ne_zero_of_mul_eq_one aux_sym_8200)
    (right_ne_zero_of_mul_eq_one aux_sym_8200)
  rw [aux_sym_8200, show P.aux_sym_61 (1 : F) = 0 by simpa using hc.fld_124 k F P 1 one_ne_zero] at hmul
  have hd := aux_lem_29044 hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one aux_sym_8200) hn aux_sym_706
  rw [hc.fld_1197 k F X P z hz]
  omega

end AuxNs4931

open IntermediateField AuxNs4931

theorem aux_sym_5633 : AuxNs4619 := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : AuxNs699 L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, h_step_26621⟩ := hπ
  have key : ∀ c : L, aux_sym_6360 (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      aux_sym_6360 (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.aux_sym_303 N := by
    intro c aux_sym_8036
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, h_step_26621 b] at aux_sym_8036 ⊢
    have hn : (π b).aux_sym_61 (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at aux_sym_8036
      simp at aux_sym_8036
    rw [aux_eq_lem_2852 hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have h_step_22516 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [aux_sym_6360] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le h_step_22516 hcle))
    have hlg : 0 ≤ aux_sym_6360 (b.1 t) := by
      simp only [aux_sym_6360, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end aux_sym_5167.AuxNs6291
