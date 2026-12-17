module
public import Proofs.Finset.NnrealFinsetCard17
public import Proofs.General.Nnreal36
public import Proofs.Measure.MeasureZmodDistExists
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200.AuxNs386

open Classical

private def aux_decl_820 {Φ : Type} {r h₀ : ℕ} (x : aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * aux_sym_637 (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def auxDef_3926 (Φ : Type) (r h₀ : ℕ) :
    auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀) // aux_decl_820 x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : auxDef_12306 (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def auxDef_925 (Φ : Type) (r h₀ : ℕ) :
    (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ aux_decl_820 x} ≃
      aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (auxDef_3926 Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl aux_decl_820)

private theorem aux_lem_29547 {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η) (auxDef_925 Φ r h₀ (Sum.inl a))) =
      auxDef_4878 r (auxDef_9186 η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [aux_lem_23518 hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [auxDef_7467, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem card_le_lem_330 (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (h_step_42554 : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast h_step_42554
  have hW : (aux_sym_637 (1 / 20) r / 400 : ℕ) ≤ aux_sym_637 (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (aux_sym_637 (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → auxDef_12306 (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ aux_sym_637 (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((aux_sym_637 (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (aux_sym_637 (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * aux_sym_637 (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : auxDef_12306 (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : aux_sym_637 (1 / 20) r + 1 ≤ 400 * (aux_sym_637 (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have h_step_7688 : (aux_sym_637 (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (auxDef_12306 (1 / 20) r h₀) :=
    calc (aux_sym_637 (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (aux_sym_637 (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((aux_sym_637 (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (auxDef_12306 (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have h_step_30515 : 0 < Fintype.card (auxDef_12306 (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have aux_sym_1276 : Fintype.card Φ * (r + 1) * (aux_sym_637 (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (auxDef_12306 (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (aux_sym_637 (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((aux_sym_637 (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (auxDef_12306 (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ h_step_7688
      _ = 640000 * (Fintype.card Φ * Fintype.card (auxDef_12306 (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast aux_sym_1276

private theorem aux_le_lem_9596 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : AuxStruct23 w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 (Box q) ∅
  have h1 := s.aux_sym_3679 E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem le_of_log_lem_5 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → aux_sym_2427} {qs : ℕ} [NeZero qs]
    {y : AuxStruct302 w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : aux_sym_7357.auxDef_12108 sc) (hS : AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (h_step_1921 : ∀ α, (P α).AuxNs149 m k₀ k₁) (h_step_51167 : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) y lo U δ) : 0 ≤ δ := by
  have h_step_42554 : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans h_step_42554 hT.1
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_8625 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have h_step_15935 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with h_step_38679
  have h_step_8187 : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have h_step_18664 : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) h_step_8187
  have : NeZero Q₀ := ⟨by exact_mod_cast h_step_18664.ne'⟩
  have h_step_21208 : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have aux_sym_2961 : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) h_step_8187
  have aux_sym_7560 : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log h_step_18664 h_step_21208
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have h_step_34892 : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have aux_sym_5417 : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr aux_sym_5417
      _ ≤ Q₀ := h_step_8187
  have h_step_50089 : lo ≤ Real.log Q₀ := (le_max_left _ _).trans aux_sym_2961
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.AuxNs3805 sc Q₀ (aux_sym_9581 h η P α) := fun α =>
    Classical.choice ((hS (P α) (h_step_1921 α)).1 Q₀ h_step_50089 hU')
  have h_step_36575 := hA (fun _ => Q₀) (fun _ => h_step_34892) (fun _ => ⟨h_step_50089, aux_sym_7560⟩) J
  obtain ⟨E, -, -, hE, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := h_step_36575.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem log_card_le_lem_96 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ h_step_27043 : ℝ},
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η) α).AuxNs149 r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AuxStruct23 w sc h η (nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : AuxStruct23 w sc h η (auxDef_4878 r (auxDef_9186 η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + h_step_27043) (o + 2 * h_step_27043) (800 * ε + o₁ sc),
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η r (auxDef_9186 η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := aux_sym_10207.aux_sym_5838.log_sqrt_le_lem_63
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ h_step_27043 hT he hS h_step_1921 hh hr h_step_42554 aux_sym_1439 hqz hz h_step_24323 hcard
    h_step_10213 hR h_step_13127 hD h_step_51167 aux_sym_9839 hUT s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_28244 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have h_step_33069 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' h_step_8625]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) h_step_8625]
  obtain ⟨h_step_29987, hpos⟩ := card_le_lem_330 Φ (r := r) h_step_42554
  obtain ⟨s₁, -, h_step_13144⟩ := hc (auxDef_925 Φ r h₀) hT he hS h_step_1921 (fun _ => aux_sym_1439) (fun _ => hqz) hz hcard h_step_10213 hR
    h_step_13127 hD (fun _ => h_step_51167) hloc h_step_24323 hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr h_step_29987)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := aux_le_lem_9596 s
  obtain ⟨s₂, hy₂⟩ := AuxStruct23.aux_eq_lem_14791 (aux_lem_29547 (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, h_step_41241⟩ := AuxStruct23.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have aux_sym_6035 : 0 ≤ δ := le_of_log_lem_5 hT hS h_step_1921 h_step_51167 hlo hδ
  have h1 := h_step_13144 δ hδ
  rw [h_step_41241, hy₂]
  have hst : aux_sym_9581 h η (fun a => nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (auxDef_925 Φ r h₀ (Sum.inl a))) = nnrealDef_224 h η r (auxDef_9186 η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [aux_lem_29547 hh]; rfl
  rw [hst] at h1
  exact of_nnreal_lem_6 le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (aux_sym_4585 Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (auxDef_13603 Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end aux_sym_10207.AuxNs200.AuxNs5531
