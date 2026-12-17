module
public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldNnrealEq
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureGaloisNumberFieldLt8
public import Proofs.Measure.MeasureGaloisNumberField82
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135.AuxNs4320.AuxNs3976

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_33412 : ∀ aux_sym_6518 : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : aux_sym_4209 L) (k₁ : κ), E.AuxNs2627 m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (E.ℛ.aux_sym_3555 a q (X k₁)) (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
          (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by
  intro aux_sym_6518
  refine ⟨aux_sym_6518 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF Θ s h_step_23016 hsA _ a k₁ h_step_34073
  classical
  haveI := E.w.aux_lem_6289
  obtain ⟨hU, h_step_55675⟩ := aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  obtain ⟨_, _, h_step_7917, _, _, h_step_7401, _, h_step_37499, h_step_50795, _, _, _⟩ := hF
  set k := aux_sym_7739 k₁ with hk
  let Ab : aux_sym_1797 → (κ → aux_sym_8728 E.w.D q) := fun o j => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 j o
  let T : aux_sym_1797 → aux_sym_8728 E.w.D q' × (κ → aux_sym_8728 E.w.D q) := fun o => (aux_sym_7894 k o, Ab o)
  let T' : aux_sym_1797 → ({b // b ≠ k} → aux_sym_8728 E.w.D q') := fun o b => aux_sym_7894 b.1 o
  let e₁ : (ι → aux_sym_8728 E.w.D q') × (κ → aux_sym_8728 E.w.D q) ≃
      (aux_sym_8728 E.w.D q' × ({b // b ≠ k} → aux_sym_8728 E.w.D q')) × (κ → aux_sym_8728 E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => aux_sym_8728 E.w.D q')) (Equiv.refl _)
  let e₂ : (aux_sym_8728 E.w.D q' × ({b // b ≠ k} → aux_sym_8728 E.w.D q')) × (κ → aux_sym_8728 E.w.D q) ≃
      (aux_sym_8728 E.w.D q' × (κ → aux_sym_8728 E.w.D q)) × ({b // b ≠ k} → aux_sym_8728 E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have h_step_23329 : AuxNs2909 (aux_sym_352 T T') := by
    have h := aux_sym_1069.aux_lem_17925 hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : AuxNs2909 (fun o k' => X k' o) := aux_sym_1069.aux_sym_9113 (E' := fun o b => aux_sym_7894 b o) h_step_7917
  have h_step_19658 : AuxNs2909 (fun o b => aux_sym_7894 b o) := aux_sym_1069.aux_sym_10511 (E := fun o k' => X k' o) h_step_7917
  have h_step_22528 : AuxNs2909 (X k₁) := ((aux_iff_lem_1763 (E := fun k' => X k')).1 hUX).1 k₁
  have h_step_35108 : ∀ b, AuxNs2909 (aux_sym_7894 b) := ((aux_iff_lem_1763 (E := fun b => aux_sym_7894 b)).1 h_step_19658).1
  have h_step_8632 : Loc Ab := (aux_sym_1069.aux_sym_10511 (E := fun o b => aux_sym_7894 b o) hU).1
  have h_step_31216 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have h_step_986 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b =>
    ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  set x := E.ℛ.aux_sym_3555 a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.auxDef_12045 aux_sym_7739 X aux_sym_7894 with hx'
  set u' := aux_sym_4518 (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) with hu'
  have h_step_1663 : auxDef_10189 (X k₁) T := by
    intro ω ω' h
    apply (h_step_55675 k₁).1 ω ω'
    have h1 : aux_sym_7894 k ω = aux_sym_7894 k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have h_step_4202 : auxDef_10189 Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : aux_sym_34 T x := (E.ℛ.fix (X k₁) h_step_31216 h_step_37499 h_step_22528).mono h_step_1663
  have h_step_14239 : AuxNs3846 x := E.ℛ.aux_sym_3123 (X k₁) h_step_31216 h_step_37499 h_step_22528
  have h_step_44322 : E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_9505 E.w.W Ab := rfl
  have h_step_50451 : aux_sym_34 T x' := by
    have h0 : aux_sym_34 T (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by rw [h_step_44322]; exact (aux_sym_9660 h_step_8632).mono h_step_4202
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have h_step_46908 : AuxNs3846 x' := by rw [hx', h_step_44322]; exact (aux_lem_13361 h_step_8632).smul t
  have h_step_53962 : aux_sym_34 T' u' := by
    refine aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 E.w _ fun b hb => ?_
    refine (E.ℛ.fix (aux_sym_7894 b) (h_step_986 b) h_step_50795 (h_step_35108 b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have h_step_51220 : AuxNs3846 u' :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_13750 E.w _ fun b _ => E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_986 b) h_step_50795 (h_step_35108 b)
  have h_step_2019 : aux_sym_34 T' (0 : E.w.W.M.F) := by
    have h := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [aux_sym_4518] using h
  have h_step_25897 : AuxNs3846 (0 : E.w.W.M.F) := aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_610
  have hsplit := (aux_lem_10403 E.w h_step_23329 hxF h_step_50451 h_step_2019 h_step_53962 h_step_14239 h_step_46908 h_step_25897 h_step_51220).2
  rw [aux_sym_4249.aux_sym_10020.aux_sym_4274, aux_sym_4249.aux_sym_10020.aux_eq_zero_lem_1076, add_zero] at hsplit
  have hgoal : aux_sym_6129 x (u' ⊞₂ x') = ↑t * aux_sym_6129 x (aux_sym_9505 E.w.W Ab) := by
    rw [aux_sym_4249.aux_sym_10020.aux_sym_7494, hsplit, hx', h_step_44322, aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359]
  rw [hgoal]
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_15694 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) := aux_sym_9833.log_card_le_lem_38 h_step_8632
    have h2 : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) = E.logCardDef_10 κ q := by
      simp only [AuxNs3964.logCardDef_10, aux_sym_8728, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ aux_sym_6518 ≤ E.sc.T :=
      (pow_le_pow_right₀ aux_sym_1266 (Nat.le_succ aux_sym_6518)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := aux_sym_10207.AuxNs205.AuxNs6105.aux_le_lem_8864 E.ℛ hc1 h_step_31216 h_step_37499 h_step_22528 h_step_8632 h_step_15694
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have aux_sym_799 : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have h_step_14050 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN aux_sym_9449
  have aux_sym_10106 := mul_le_mul_of_nonneg_right aux_sym_799 h_step_14050
  nlinarith

end aux_sym_10207.AuxNs4135.AuxNs4320.AuxNs3976

end
