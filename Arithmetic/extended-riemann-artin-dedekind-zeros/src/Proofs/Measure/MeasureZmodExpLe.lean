module
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_le_lem_710 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem log_sqrt_le_lem {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (h_step_54337 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := log_le_lem_710 hS₁
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have aux_sym_4352 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have aux_sym_10045 : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have aux_sym_5417 : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ aux_sym_6035]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ aux_sym_6035]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have aux_sym_9176 : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem log_sqrt_of_zmod_lem_4 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ h_step_27043 z R D o : ℝ} {θ : ℝ≥0}
    (hr : AuxStruct74 S S₁ h_step_27043) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (h_step_12873 : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : AuxStruct302 w (∀ α, ZMod (q α))} (h : AuxNs243 y R D o) :
    AuxNs243 (aux_sym_7357.auxDef_6047 θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * h_step_27043) := by
  have hS₁ := hr.fld_2679
  have hS0 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with h_step_24134
  have h_step_41537 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [h_step_24134, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have aux_sym_4352 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, aux_sym_4352, hu2]; nlinarith
    nlinarith [h2]
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_27720 : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (h_step_27044 α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (h_step_27720 α).ne'),
      Real.log_prod (fun α _ => (h_step_27044 α).ne'), Real.log_prod (fun α _ => (h_step_27720 α).ne'),
      mul_pow, aux_sym_4352, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (h_step_27720 α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have h_step_14683 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have h_step_3314 := log_sqrt_le_lem hS₁ hr.fld_1423 h_step_54337 hr.fld_2776 h_step_14683 hu1 hsS
  have hL := log_le_lem_710 hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have h_step_4953 := hr.fld_1307
  have h1 := aux_sym_7357.log_of_zmod_nnreal_lem_9 (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold aux_sym_7357.auxDef_6047
  refine aux_lem_32701 (aux_lem_9576 _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem of_nnreal_lem_344 {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).AuxNs149 m k₀ k₁) (α : σ) : (nnrealDef_87 θ P α).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k aux_sym_8036 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => aux_sym_8036 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem eq_of_nnreal_lem_252 {σ : Type} (θ : ℝ≥0) (P : σ → aux_sym_2427) (h η : ℝ) (α : σ) :
    (nnrealDef_87 θ P α).aux_sym_3831 h η = fun j μ => min ((P α).aux_sym_3831 h η j μ) θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_87]
  split_ifs <;> simp

theorem eq_of_nnreal_lem_8 {σ : Type} (θ : ℝ≥0) (P : σ → aux_sym_2427) (h η : ℝ) (α : σ) :
    (nnrealDef_34 θ P α).aux_sym_3831 h η = fun j μ => (P α).aux_sym_3831 h η j μ - θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_34]
  split_ifs <;> simp

theorem aux_le_lem_3566 {sc : AuxStruct286} (hT : 1 ≤ sc.T) : aux_sym_7357.auxDef_10536 sc ≤ o₁ sc := by
  unfold aux_sym_7357.auxDef_10536 o₁ aux_sym_7357.aux_decl_302
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem zmod_lem_79 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, AuxStruct302 w (ZMod (Sum.elim q q' x))) :
    aux_sym_7087 (aux_sym_254 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (aux_sym_1256.aux_lem_18682 _)
        (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => F (Sum.inl α)) (AuxStruct302.aux_decl_151 fun α => F (Sum.inr α)))) (AuxStruct302.aux_decl_151 F) 0 := by
  intro X hX
  obtain ⟨h_step_45997, hI⟩ := (aux_iff_lem_1763 (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨aux_lem_17726 ((F x).mean _ (h_step_45997 x)), (F x).fix _ (h_step_45997 x)⟩
  have heq : (aux_sym_254 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (aux_sym_1256.aux_lem_18682 _)
      (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => F (Sum.inl α)) (AuxStruct302.aux_decl_151 fun α => F (Sum.inr α)))).Y X = (AuxStruct302.aux_decl_151 F).Y X := by
    show _ = aux_sym_4518 Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [finset_eq_lem_92 hK hmem]
    rfl
  rw [heq, dist_self]

theorem eq_of_nnreal_lem_509 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : ZmodDistLogStruct2 w sc q a) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) : aux_sym_7357.ZmodNnrealStruct (e ▸ ζ) ∧ (e ▸ ζ).toAuxStruct302 = ζ.toAuxStruct302 := by
  subst e; exact ⟨hζ, rfl⟩

theorem nonempty_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.AuxNs3805 sc Q a)) : Nonempty (w.AuxNs3805 sc Q b) := by
  subst e; exact h

theorem nnreal_lem_20 {P P' : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (hP' : P'.AuxNs149 m k₀ k₁) :
    aux_sym_2427.AuxNs149 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_step_48525, h2', h_step_54981, h_step_6129⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k aux_sym_8036 => ?_⟩
  · have := add_le_add (h1 k hab) (h_step_48525 k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, h_step_54981 i k hi]
  · by_cases h0 : P i k = 0
    · refine h_step_6129 i k fun h_step_51736 => aux_sym_8036 ?_
      simp [h0, h_step_51736]
    · exact h4 i k h0

theorem nnreal_lem_54 (P P' : aux_sym_2427) (h η : ℝ) :
    aux_sym_2427.aux_sym_3831 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + P'.aux_sym_3831 h η) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem aux_lem_22123 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (he : e ≤ e') : aux_sym_7087 y y' e' := fun X hX => (h X hX).trans he

theorem aux_lem_17280 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ}
    (h : aux_sym_7087 y y' e) (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem exp_log_le_lem_90 {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem log_le_lem_454 {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have := Real.exp_one_lt_d9
    have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans h_step_42554 hT)
  have h_step_53901 : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have aux_sym_2439 : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [aux_sym_2439 α])
  choose Q h_step_8187 hQe hQl using fun α => exp_log_le_lem_90 (hx0 α)
  choose Q₂ h_step_2501 h_step_51679 h_step_16135 using fun α => exp_log_le_lem_90 (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_step_8187 α
  have h_step_9729 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast h_step_2501 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [h_step_51167 α])
    linarith
  refine ⟨Q, Q₂, h_step_8187, h_step_2501, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (h_step_27044 α), h_step_53901]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (h_step_18664 α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [h_step_53901]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := h_step_51679 α
  · rw [Real.le_log_iff_exp_le (h_step_18664 α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (h_step_9729 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (h_step_51679 α)
  · linarith [h_step_16135 α, hxu α]

end aux_sym_10207.AuxNs3428
