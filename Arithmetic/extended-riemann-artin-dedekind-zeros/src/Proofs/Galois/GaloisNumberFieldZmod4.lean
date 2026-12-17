module

public import Proofs.Galois.GaloisNumberFieldNnreal3
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldZmod
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldEq111
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureTendstoNhdsEqZero2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs724

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ f : κ → AuxNs3964.AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.algHomFinsetSumDef_4 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs421 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      aux_sym_6129 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.auxDef_5154 aux_sym_7739 N X aux_sym_7894) ≤ E.logCardDef_10 κ q + (E.Z ^ k)⁻¹ := by
  intro aux_sym_6518 k
  obtain ⟨k', c₁, h₁⟩ := AuxNs3964.card_le_lem_402 (L := L) aux_sym_6518 k
  obtain ⟨c₂, h₂⟩ := AuxNs3964.aux_le_lem_2430 hH k'
  obtain ⟨c₃, h₃⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) aux_sym_6518
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF f hf hd r N ht hr hS hq hN
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF).1
  obtain ⟨hm1, h_step_38147, -, h_step_44439, -, -, h_step_38384, -, h_step_47823, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have aux_sym_10234 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨aux_sym_6804⟩
  set T : aux_sym_1797 → ι → aux_sym_8728 E.w.D q' := fun o b => aux_sym_7894 b o with h_step_53689
  set T' : aux_sym_1797 → κ → aux_sym_8728 E.w.D q := fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o with h_step_24242
  set V : aux_sym_1797 → ι → aux_sym_8728 E.w.D N := fun o b => zmodDef_268 (E.w.aux_decl_33 1) N (E.w.algHomDef_175 1 (aux_sym_7894 b) o) with h_step_49860
  have hUp : AuxNs2909 (aux_sym_352 T T') := hU
  have hUT : AuxNs2909 T := AuxNs2909.aux_decl_90 hUp
  have hUT' : AuxNs2909 T' := AuxNs2909.snd hUp
  have h_step_35108 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => AuxNs2909.aux_sym_62 hUT b
  have h_step_26635 := GaloisNumberFieldNs57.of_coprime_lem_3 E aux_sym_7894 hUT r N hq hN
  have hUV : AuxNs2909 V := AuxNs2909.snd h_step_26635
  have h_step_43910 : auxDef_10189 V T := by
    intro ω ω' h
    funext b
    have hb : aux_sym_7894 b ω = aux_sym_7894 b ω' := congrFun h b
    simp only [h_step_49860]
    change zmodDef_268 (E.w.aux_decl_33 1) N (aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7894 b ω)) = zmodDef_268 (E.w.aux_decl_33 1) N (aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7894 b ω'))
    rw [hb]
  set G : ι → AuxNs3964.AuxNs2220 L := fun b => AuxNs3964.finsetSumDef_124 aux_sym_7739 f b with h_step_15761
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, aux_sym_8036⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk h_step_3248 => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm h_step_3248) (e2.trans e1.symm) τ j aux_sym_8036
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have h_step_20527 : ∀ b, E.AuxNs2627 m (E.aux_sym_205 (G b)) q' := fun b => E.aux_lem_27419 (G b) (hG b) hm1 hmn h_step_38147 h_step_47823
  have h_step_32598 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, (h_step_20527 b).2.2.2.1⟩
  have h_step_3006 : ∀ b, E.aux_sym_8338 (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.aux_sym_205 (G b) := by
    intro b
    funext τ k μ
    simp only [AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h_step_51779 : ∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (E.aux_sym_205 (G b)) := by
    intro b
    have h := h₂ E h_step_26162 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 h_step_38147 hmn hr (hG b)
      (by rw [h_step_3006]; exact (h_step_20527 b).2.2.2.1) (by rw [h_step_3006]; intro _ _ _; exact le_rfl) (ht b)
    rwa [h_step_3006] at h
  have h_step_40475 : ∀ b, aux_sym_34 T (E.ℛ.aux_sym_3555 (E.aux_sym_205 (G b)) q' (aux_sym_7894 b)) := by
    intro b g hg
    refine E.ℛ.fix (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_step_23151 : aux_sym_34 T (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) := (aux_lem_5172 T).1.aux_sym_4518 fun b _ => h_step_40475 b
  have h_step_7475 := aux_sym_9833.Field.Ext.aux_lem_1820 E.w.toExt
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} := ⟨by
      have h0 := aux_lem_13361 (W := E.w.W) (Loc.aux_decl_1006 hUT'.1 (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
      rwa [aux_eq_zero_lem_579] at h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_18367 : AuxNs3846 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) :=
    h_step_1813.aux_sym_4518 fun b _ => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b)
  have h_step_44322 : aux_sym_34 T' (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_sym_9660 hUT'.1
  have hAN : AuxNs3846 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_lem_13361 hUT'.1
  have h_step_37408 : aux_sym_34 T (aux_sym_9505 E.w.W V) := aux_sym_34.mono (aux_sym_9660 hUV.1) h_step_43910
  have h_step_45425 : AuxNs3846 (aux_sym_9505 E.w.W V) := aux_lem_13361 hUV.1
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep V T' := (AuxNs2909.aux_lem_150 hUp).mono h_step_43910 (fun _ _ h => h)
  have h_step_45346 : E.auxDef_5154 aux_sym_7739 N X aux_sym_7894 = aux_sym_9505 E.w.W V ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894 := (aux_sym_9780 (W := E.w.W) h_step_23585).1
  have hsplit := aux_sym_10207.AuxNs4135.aux_lem_10403 E.w hUp h_step_23151 h_step_37408 h_step_44322 h_step_44322 h_step_18367 h_step_45425 hAN hAN
  have hnA : aux_sym_6129 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) = E.logCardDef_10 κ q := by
    rw [aux_sym_2604, show E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_9505 E.w.W T' from rfl, AuxNs3964.log_card_eq_lem_20 E T' hUT',
      AuxNs3964.logCardDef_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_step_27681 : Real.log (Fintype.card (ι → aux_sym_8728 E.w.D N)) ≤ E.Z ^ aux_sym_6518 := by
    refine le_trans ?_ h_step_38384
    rw [AuxNs3964.logCardDef_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have h_step_48168 : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero aux_sym_6804
    gcongr
  have h_step_49045 : aux_sym_2804 (aux_sym_9505 E.w.W V) ≤ E.Z ^ aux_sym_6518 := by
    have h2 := AuxNs3964.log_card_eq_lem_20 E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ aux_sym_6518 := one_le_pow₀ aux_sym_10234
    have h0 := aux_sym_6881 (aux_sym_9505 E.w.W V)
    nlinarith
  have h_step_30639 : E.AuxNs458 (aux_sym_9505 E.w.W V) := by
    have h := h₃ E h_step_29921 (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → aux_sym_8728 E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ aux_sym_10234)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => h_step_27681) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have h_step_479 := h₁ E h_step_20940 (ν := ι) m r (fun b => E.aux_sym_205 (G b)) (fun _ => q') aux_sym_7894 (fun b => E.aux_sym_81 r (aux_sym_7894 b)) V
    (aux_sym_9505 E.w.W V) h_step_44439 h_step_38147 hr h_step_20527 h_step_51779 (fun _ => hS) hUT h_step_26635
    (fun b => by rw [AuxNs1721.aux_eq_zero_lem_490 (fun o h => h rfl)]; linarith [E.sc.aux_sym_3445]) h_step_30639 h_step_49045
    (aux_sym_9660 hUV.1)
  have h_step_23599 := E.S.res.aux_le_lem_2150 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) (aux_sym_9505 E.w.W V)
  rw [h_step_45346, hsplit.2, hnA]
  have : aux_sym_6129 (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894) (aux_sym_9505 E.w.W V) ≤ (E.Z ^ k)⁻¹ := h_step_23599.trans h_step_479
  linarith

end aux_sym_10207.AuxNs724

end
