module
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodLogEq2
public import Proofs.Measure.MeasureDistExpLe3
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureNnrealFinsetEq4
public import Proofs.Measure.MeasureZmodSqrtEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem aux_eq_lem_842 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} {P : σ → aux_sym_2427} {aux_sym_2117 : ℕ} [NeZero aux_sym_2117]
    {t t' : σ} (ht : t = t') (j : w.AuxNs3805 sc aux_sym_2117 ((P t).aux_sym_3831 h η)) :
    (cast (congrArg (fun u => w.AuxNs3805 sc aux_sym_2117 ((P u).aux_sym_3831 h η)) ht) j).toAuxStruct96.toAuxStruct302 = j.toAuxStruct96.toAuxStruct302 := by
  subst ht
  rfl

theorem aux_exists_lem_107 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : AuxStruct23 w sc h η P q D R o ε) :
    ∃ s' : AuxStruct23 w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h_step_34777 : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), AuxNs207.aux_sym_254 g (AuxNs207.aux_lem_18682 g) s.y,
    AuxNs207.aux_lem_9576 (AuxNs207.aux_lem_18682 g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have aux_sym_5944 : AuxNs2909 fun o => g (X o) := AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 g) X hX
    have h1 := s.aux_sym_3679 _ aux_sym_5944
    have h2 := aux_eq_lem_1052 d (fun α => (s.ζ α).toAuxStruct302) _ aux_sym_5944
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((AuxStruct302.aux_decl_151 fun a => (s.ζ (d a)).toAuxStruct302).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' h_step_16042 J'
    let J : ∀ α, w.AuxNs3805 sc (Q' (d.symm α)) ((P α).aux_sym_3831 h η) := fun α =>
      cast (congrArg (fun t => w.AuxNs3805 sc (Q' (d.symm α)) ((P t).aux_sym_3831 h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have aux_sym_5952 : ∀ α, (J α).toAuxStruct96.toAuxStruct302 = (J' (d.symm α)).toAuxStruct96.toAuxStruct302 := fun α =>
      aux_eq_lem_842 (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => h_step_16042 (d.symm α)) J
    have h1 := aux_lem_28672 hA' (AuxNs207.aux_lem_18682 g)
    let aux_sym_1855 : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := aux_lem_17874 h1 aux_sym_1855
    have h_step_42453 : aux_sym_7087 (AuxNs207.aux_sym_254 aux_sym_1855 (AuxNs207.aux_lem_18682 aux_sym_1855) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_decl_151 fun a => (J' a).toAuxStruct96.toAuxStruct302) 0 := by
      intro A h_step_1139
      have h4 := aux_eq_lem_1052 d.symm (fun a => (J' a).toAuxStruct96.toAuxStruct302) A h_step_1139
      have hpi : (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) = AuxStruct302.aux_decl_151 fun α => (J' (d.symm α)).toAuxStruct96.toAuxStruct302 := by
        congr 1
        funext α
        exact aux_sym_5952 α
      show dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => aux_sym_1855 (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := aux_lem_9056 h2 h_step_42453
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (zmodDef_292 (aux_sym_1855 A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      aux_sym_1855 A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [h_step_34777]
    rfl

theorem log_sum_le_lem_11 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold aux_sym_2427.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨aux_sym_6142, aux_sym_6640⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : logDef_54 η ≤ 0 := by
      unfold logDef_54
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem log_sqrt_le_lem_2 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ h_step_27043 ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (auxDef_4878 m f α).AuxNs149 m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * h_step_27043 ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : AuxStruct23 w sc h η (auxDef_4878 m f) (fun _ => qs) D R o ε, aux_sym_1607 s.y ≤ ν →
      ∃ S' : sqrtCardDef_2 w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := log_sqrt_le_lem_4
  obtain ⟨c₂, hc₂⟩ := log_sqrt_le_lem_53
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ h_step_27043 ν e N E ρ o' ε' h_step_50137 he hSup h_step_1921 hh aux_sym_1439
    hqz aux_sym_10234 h_step_15469 h_step_35465 h_step_12378 h_step_4520 hN1 h_step_14040 h_step_13127 h_step_44574 hRS h_step_14946 hR1 h_step_48966 h_step_31800 h_step_51167 h_step_15378 hUT hDE hρ ho' hε' s h_step_6090
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) h_step_50137.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_28603 : (1 : ℝ) ≤ S₁ := by linarith [h_step_4520.fld_2679]
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [h_step_4520.fld_1307])
  have hS0 : 0 ≤ S := by linarith [h_step_4520.fld_1307]
  have aux_sym_4548 : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_step_21920 : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have h_step_10577 : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have h_step_12873 : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg aux_sym_7333 (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h_step_35174) h_step_12873]
  have h_step_22190 : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right h_step_35174 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_step_33197 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h_step_14001 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h_step_52775 : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_step_8625
    linarith
  have h_step_17391 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_step_8625
    linarith
  have h_step_42836 : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, h_step_37220, -⟩ := hc₁ (P := auxDef_4878 m f) (q := fun _ => qs) N h_step_50137 h_step_21920 hSup h_step_1921 (fun _ => aux_sym_1439)
    (fun _ => hqz) aux_sym_10234 (hcz.trans h_step_14040) h_step_4520 hRS (hcz.trans h_step_13127) hD (fun _ => h_step_42836) h_step_52775 h_step_15469 hUT hN1 h_step_44574 h_step_22190
    h_step_14946 h_step_31800 Fintype.card_pos s h_step_6090
  have h_step_7409 : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_33551 : ∀ p : Fin N × (Λ × Fin (m + 1)), (aux_sym_7643 m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [aux_sym_7643]
      push_cast
      exact h_step_12378 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have h_step_31435 : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (aux_sym_7643 m e p.2) := fun p => by
    simp only [aux_sym_7643]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact h_step_35465 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, h_step_39202⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => aux_sym_7643 m e p.2) h_step_50137 h_step_10577 hSup
    (fun p => h_step_1921 p.2) (fun _ => aux_sym_1439) (fun _ => hqz) aux_sym_10234 (by rw [h_step_7409]; exact h_step_14040) h_step_4520 hR1
    (by rw [h_step_7409]; exact h_step_13127) h_step_48966 (fun _ => h_step_42836) h_step_17391 h_step_15469 hUT h_step_33551 h_step_31435 hpos s1
  obtain ⟨aux_sym_7098, h_step_18970⟩ := aux_exists_lem_107 (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have h_step_37089 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_1224 : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_28603 (by norm_num)) h_step_39578
  have hsum := log_sum_le_lem_11 η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨aux_sym_9858, h_step_6837⟩ := AuxStruct23.mono (D' := logCardSumDef_2 h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold logCardSumDef_2
      rw [h_step_37089]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [h_step_37089, h_step_7409]
      exact hρ)
    ho' (by linarith) (show AuxStruct23 w sc h η (auxDef_4878 m fun α : Fin N × Λ => f α.2) (aux_sym_7643 m e) _ _ _ _ from aux_sym_7098)
  refine ⟨aux_sym_9858, fun δ hA => ?_⟩
  have h1 : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η fun p : Fin N × (Λ × Fin (m + 1)) => auxDef_4878 m f p.2) s1.y lo U δ := by
    rw [h_step_37220]
    exact of_nnreal_lem_45 hN1 hA
  have h3 := h_step_18970 lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (h_step_39202 δ h1)
  have h4 : aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m fun α : Fin N × Λ => f α.2) aux_sym_7098.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [h_step_6837]
  exact of_nnreal_lem_6 (by linarith) (by linarith) h4

end aux_sym_10207.AuxNs200.AuxNs5531
