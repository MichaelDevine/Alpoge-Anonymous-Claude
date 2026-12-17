module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem log_le_lem_834 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_le_lem_578 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem aux_le_lem_8691 {x S₁ h_step_27043 : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ h_step_27043) :
    20 * √x * (1 + Real.log (√x / h_step_27043)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hδ
  have aux_sym_7299 : 3 ≤ Real.log S₁ := log_le_lem_834 hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have aux_sym_799 : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have aux_sym_9449 : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have h_step_15171 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log aux_sym_9449 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_27043 ≤ S₁ := by
    rw [div_le_iff₀ aux_sym_6035]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / h_step_27043) ≤ 1 + 1.5 * L := by
    have h1 : t / h_step_27043 ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv aux_sym_9449.le
    have h2 : Real.log (t / h_step_27043) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul aux_sym_9449.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg aux_sym_9449.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_8996 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_step_12595 : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_578
      linarith
    have h_step_14704 : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_step_14704
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [h_step_8996]; have := mul_le_mul_of_nonneg_left h_step_12595 (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have aux_sym_7858 : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem aux_le_lem_1799 {sc : AuxStruct286} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : aux_sym_7357.aux_decl_302 sc k ≤ o₁ sc := by
  unfold o₁ aux_sym_7357.aux_decl_302
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem log_sqrt_le_lem_53 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * h_step_27043) (ε + o₁ sc),
        s'.y = aux_decl_105 1 q' s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 q' _ hT _ hS hP aux_sym_1439 hz aux_sym_10234 hcz hr hR
    h_step_32146 hD h_step_51167 hlo _ h_step_832 h_step_55426 h_step_21401 hcard0 s
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) aux_sym_10234) hcz
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_39069 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_7959 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
    have := h_step_55426 α
    nlinarith [h_step_39069 α]
  have h_step_30448 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_step_39069 α]) (h_step_22689 α)).trans (h_step_7959 α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (h_step_21401 α) (h_step_30448 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_7333 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (aux_sym_1386 α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have h_step_2986 : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le aux_sym_4786]
      have := Real.exp_one_lt_d9
      have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have h_step_42131 : (10 : ℝ) ≤ sc.T := h_step_42554.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_step_51167 α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨aux_sym_6353, hQf⟩ : ∃ aux_sym_6353 : σ → ℕ, ∀ α, aux_sym_6353 α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have h_step_18664 : ∀ α, 0 < aux_sym_6353 α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (aux_sym_6353 α) := fun α => ⟨(h_step_18664 α).ne'⟩
  have h_step_9559 : ∀ α, Real.exp (M α) ≤ aux_sym_6353 α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have h_step_36827 : ∀ α, M α ≤ Real.log (aux_sym_6353 α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast h_step_18664 α)]; exact h_step_9559 α
  have h_step_52235 : ∀ α, Real.log (aux_sym_6353 α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast h_step_18664 α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (aux_sym_7333 α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((aux_sym_6353 α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have h_step_53901 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ aux_sym_6353 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [aux_sym_1386 α]), h_step_53901]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ aux_sym_6353 α := h_step_9559 α
  have h_step_18382 : ∀ α, lo ≤ Real.log (aux_sym_6353 α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (h_step_36827 α)
  have h_step_6071 : ∀ α, Real.log (aux_sym_6353 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_step_52235 α, hMU α]
  have J : ∀ α, w.AuxNs3805 sc (aux_sym_6353 α) ((P α).aux_sym_3831 h η) := fun α =>
    ((hS (P α) (hP α)).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)).some
  have hcell := aux_sym_7357.card_of_log_nnreal_lem_11 (a := fun α => (P α).aux_sym_3831 h η) (Q := aux_sym_6353) h_step_55426 hQ
    (fun α => (h_step_6071 α).trans h_step_832) hT hcard J s.good hζ'
  have h_step_45509 : 0 < S₁ := by linarith [hr.fld_2679]
  have h_step_42472 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := aux_le_lem_8691 h_step_42472 h_step_32146 hr.fld_2679 hr.fld_1423
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have h_step_23173 : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h_step_42472
  have h_step_976 : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.fld_2679])
      _ = S₁ := Real.sqrt_sq h_step_45509.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [aux_sym_1386 α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.fld_1307]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have aux_sym_8683 := AuxNs207.log_of_zmod_nnreal_lem_5 hr 1 (by push_cast; linarith [hr.fld_2679]) q' h_step_23173 h_step_976 hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', aux_decl_105 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine AuxNs207.aux_lem_32701 aux_sym_8683 (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := aux_sym_7087.aux_decl_105 1 q' s.aux_sym_3679 X hX
    have a2 := hcell X hX
    have he : aux_sym_7357.aux_decl_302 sc 2 ≤ o₁ sc := aux_le_lem_1799 aux_sym_9572 (by norm_num)
    have aux_sym_7858 := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((aux_decl_105 1 q' s.y).Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X)
        ≤ dist ((aux_decl_105 1 q' s.y).Y X) ((aux_decl_105 1 q' (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X) +
          dist ((aux_decl_105 1 q' (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X)
            ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (aux_sym_9581 h η P α)) := fun Q _ _ h_step_37700 α =>
      (hS (P α) (hP α)).1 (Q α) (h_step_37700 α).1 (h_step_37700 α).2
    have := aux_sym_7357.log_of_zmod_card_lem hT hcard h_step_832 h_step_55426 h_step_51167 s.y hex hab
    exact of_nnreal_lem_6 le_rfl (by linarith [aux_le_lem_1799 (sc := sc) aux_sym_9572 (k := 2) (by norm_num)]) this

end aux_sym_10207.aux_sym_5838
