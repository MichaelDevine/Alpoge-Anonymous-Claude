module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterDistEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3225

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

section h_step_20488

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem eq_of_nnreal_lem_21 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : ZmodDistLogStruct2 w sc n a) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) : ∃ ζ' : ZmodDistLogStruct2 w sc n b, ζ'.toAuxStruct302 = ζ.toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem zmod_lem_33 {w : aux_sym_9833.AuxNs1686} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, AuxStruct302 w (ZMod (Q s))) :
    aux_sym_7087 (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (aux_sym_1256.aux_lem_18682 _)
        (AuxStruct302.box (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)) (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)))) (AuxStruct302.aux_decl_151 F) 0 := by
  intro X hX
  have hZ' := (aux_iff_lem_1763 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨aux_lem_17726 ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := finset_eq_lem_92 hK hmem
  have hL : (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (aux_sym_1256.aux_lem_18682 _)
        (AuxStruct302.box (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)) (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)))).Y X =
      aux_sym_4518 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        aux_sym_4518 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (AuxStruct302.aux_decl_151 F).Y X = aux_sym_4518 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end h_step_20488

section h_step_8280

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem eq_of_nnreal_lem_188 (K : σ → aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (nnrealDef_87 θ K α).aux_sym_3831 h η = fun m μ => min (aux_sym_9581 h η K α m μ) θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_87, aux_sym_9581]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem eq_of_nnreal_lem_203 {K P : σ → aux_sym_2427} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).aux_sym_3831 h η = fun m μ => aux_sym_9581 h η K α m μ - θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, aux_sym_9581]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma of_nnreal_lem_18 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (aux_sym_706 : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : aux_sym_2427.AuxNs149 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp [h3 j k hj, aux_sym_706]
  · exact h4 j k fun h => aux_sym_8036 (by simp [h, aux_sym_706])

private lemma eq_of_nnreal_lem_67 (P : aux_sym_2427) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (aux_sym_706 : f 0 = 0) :
    aux_sym_2427.aux_sym_3831 (fun j k => f (P j k)) h η = fun j μ => f (aux_sym_2427.aux_sym_3831 P h η j μ) := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs <;> simp [aux_sym_706]

private lemma exp_log_le_lem_131 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma sqrt_le_lem_41 {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have aux_sym_1930 : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [aux_sym_1930]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end h_step_8280

theorem zmod_log_le_lem_20 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → aux_sym_2427} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s : ℝ} (θ : ℝ≥0) (u : AuxStruct302 w (∀ α, ZMod (q α))),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AuxNs149 m k₀ k₁) → (∀ α, (P' α).AuxNs149 m k₀ k₁) → (∀ α, (P α).AuxNs149 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η K α),
      aux_sym_7087 u (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₁ α) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_27043)) + 20 ≤ S₁ → D ≤ aux_sym_4890 / 10 ^ 9 →
    ∃ st : AuxStruct23 w sc h η (Sum.elim (nnrealDef_87 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log aux_sym_4890)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_27043)) + 20) (o + (20 + 4 * θ) * h_step_27043) (ε + aux_sym_7357.auxDef_10536 sc),
      st.y = aux_sym_7357.auxDef_6047 θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s θ u
    hT _ hSup hK _ hP h_step_54337 h_step_37396 hKP _ hcard hUT hlo _ aux_sym_10234 h_step_51167 aux_sym_1439 h_step_14307 _ h_step_22324 _ h_step_19041 _ _ h_step_42453 h_step_45477 aux_sym_8683 _ _ _ _ _
    h_step_4520 hs1 hsS h_step_52458 hRS hR' h_step_48966
  have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_11388 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have aux_sym_5406 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ aux_sym_9572
  have h_step_43253 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_step_14307 α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), h_step_14307 α, aux_sym_5406 10]
  have h_step_27059 : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), h_step_19041 α, aux_sym_5406 c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), h_step_22324 α, aux_sym_5406 10]
    linarith
  have h_step_7853 : ∀ α, zc ≤ Real.log (qx α) := fun α => (aux_sym_1439 α).trans (Real.log_le_log (pos _) (h_step_27059 α))
  have h_step_46997 : ∀ α, zc ≤ Real.log (q α) := fun α => (h_step_7853 α).trans (Real.log_le_log (pos _) (hxq α))
  have h_step_3475 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (h_step_3475 α)
  have h_step_38262 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_51167 α]
  have h_step_55833 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.AuxNs3805 sc n fun j μ => f (aux_sym_9581 h η K α j μ)) := by
    intro f hf aux_sym_706 hf1 α n _ h1 h2
    have := (hSup _ (of_nnreal_lem_18 (hK α) f hf aux_sym_706 hf1)).1 n h1 h2
    rwa [eq_of_nnreal_lem_67 _ _ _ f aux_sym_706] at this
  have h_step_41688 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodDistLogStruct2 w sc n (fun j μ => f (aux_sym_9581 h η K α j μ)), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro f hf aux_sym_706 hf1 α n _ h1 h2
    have := (hSup _ (of_nnreal_lem_18 (hK α) f hf aux_sym_706 hf1)).2 n h1 h2
    rwa [eq_of_nnreal_lem_67 _ _ _ f aux_sym_706] at this
  have h_step_27794 : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  choose Q₀ h_step_20239 h_step_14410 h_step_16771 using fun α => exp_log_le_lem_131 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_step_20239 α).ne'⟩
  have h_step_37708 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← h_step_27794 _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (h_step_14410 α)
  have h_step_43500 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_step_14410 α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have h_step_12315 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := h_step_16771 α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [h_step_51167 α])
    linarith
  choose Q₂ h_step_9729 h_step_39512 h_step_45119 using fun α => exp_log_le_lem_131 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_step_9729 α).ne'⟩
  have h_step_48125 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← h_step_27794 _ (pos _)]; exact h_step_39512 α
  have h_step_50756 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_step_39512 α)
    rw [Real.log_exp] at this
    linarith [h_step_43500 α]
  have h_step_54957 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_12315 α]
  have h_step_375 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_45119 α, h_step_12315 α]
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_54957 α).trans hUT
  have h_step_24580 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_375 α).trans hUT
  have h_step_19281 : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have h_step_13848 : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have h_step_46005 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have aux_sym_10064 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have h_step_13610 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have h_step_54355 : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have aux_sym_6907 : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have h_step_1892 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have aux_sym_949 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have h_step_10184 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η K α) := fun α =>
    (h_step_55833 id monotone_id rfl (fun _ hx => hx) α (q α) (h_step_45477 α) (h_step_3475 α)).some
  choose h_step_48389 h_step_37729 h_step_21185 using fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 hT (h_step_38262 α) (J α)
  choose h_step_49150 h_step_6966 using fun α => h_step_41688 _ h_step_19281 (by simp) h_step_54355 α (q α) (h_step_46997 α) (h_step_3475 α)
  choose h_step_44586 h_step_25168 using fun α => h_step_41688 _ h_step_13848 (by simp) aux_sym_6907 α (qx α) (h_step_7853 α) (hUx α)
  choose h_step_33576 h_step_38405 using fun α => h_step_41688 _ h_step_13848 (by simp) aux_sym_6907 α (q α) (h_step_46997 α) (h_step_3475 α)
  choose h_step_39718 h_step_22581 using fun α => h_step_41688 _ h_step_46005 (by simp) h_step_1892 α (q α) (h_step_46997 α) (h_step_3475 α)
  choose h_step_14729 h_step_43173 using fun α => h_step_41688 _ aux_sym_10064 (by simp) aux_sym_949 α (q α) (h_step_46997 α) (h_step_3475 α)
  choose h_step_43552 h_step_45621 using fun α => h_step_41688 _ h_step_13610 (by simp) h_step_10184 α (q α) (h_step_46997 α) (h_step_3475 α)
  have h_step_26491 := aux_sym_7357.log_nnreal_le_lem_13 (a := aux_sym_9581 h η K) h_step_54337 h_step_37396 hT hσ h_step_48389 h_step_49150 h_step_44586 h_step_33576 h_step_21185 h_step_6966 h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552
    h_step_22581 h_step_43173 h_step_45621 h_step_43253 h_step_37708 h_step_183
    (fun α => ⟨h_step_55833 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (h_step_43500 α) (h_step_54957 α),
      h_step_55833 _ h_step_19281 (by simp) h_step_54355 α (Q₀ α) (h_step_43500 α) (h_step_54957 α),
      h_step_55833 _ h_step_13848 (by simp) aux_sym_6907 α (Q₀ α) (h_step_43500 α) (h_step_54957 α)⟩)
    (fun α => ⟨h_step_55833 _ h_step_46005 (by simp) h_step_1892 α (Q₀ α) (h_step_43500 α) (h_step_54957 α),
      h_step_55833 _ aux_sym_10064 (by simp) aux_sym_949 α (Q₀ α) (h_step_43500 α) (h_step_54957 α),
      h_step_55833 _ h_step_13610 (by simp) h_step_10184 α (Q₀ α) (h_step_43500 α) (h_step_54957 α)⟩)
    Q₂ h_step_48125 h_step_24580 (fun α => h_step_55833 _ h_step_19281 (by simp) h_step_54355 α (Q₂ α) (h_step_50756 α) (h_step_375 α))
  have h_step_50804 : aux_sym_7087 u (AuxStruct302.aux_decl_151 fun α => (h_step_48389 α).toAuxStruct302) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toAuxStruct96.toAuxStruct302) = fun α => (h_step_48389 α).toAuxStruct302 := funext fun α => (h_step_37729 α).symm
    have := h_step_42453 J
    rwa [e] at this
  have h1 := aux_sym_10207.aux_sym_7357.aux_sym_7087.zmod_nnreal_aux (q' := qx) θ h_step_50804
  have aux_sym_9614 : ∀ i, ∃ ζ' : ZmodDistLogStruct2 w sc (q i) ((nnrealDef_87 θ K i).aux_sym_3831 h η), ζ'.toAuxStruct302 = (h_step_49150 i).toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct ζ' :=
    fun i => eq_of_nnreal_lem_21 (eq_of_nnreal_lem_188 K θ h η i).symm (h_step_49150 i) (h_step_6966 i)
  have hSR : ∀ i, ∃ ζ' : ZmodDistLogStruct2 w sc (qx i) ((P i).aux_sym_3831 h η), ζ'.toAuxStruct302 = (h_step_44586 i).toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct ζ' :=
    fun i => eq_of_nnreal_lem_21 (eq_of_nnreal_lem_203 hKP h η i).symm (h_step_44586 i) (h_step_25168 i)
  choose h_step_1902 h_step_32273 h_step_54164 using aux_sym_9614
  choose h_step_30190 h_step_36850 h_step_12998 using hSR
  let h_step_26214 : ∀ s, ZmodDistLogStruct2 w sc (Sum.elim q qx s) ((Sum.elim (nnrealDef_87 θ K) P s).aux_sym_3831 h η) := fun s =>
    match s with
    | Sum.inl i => h_step_1902 i
    | Sum.inr i => h_step_30190 i
  have h_step_33878 : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
    linarith
  have h_step_32952 := aux_sym_7357.log_of_zmod_nnreal_lem_9 (q' := qx) h_step_4520 θ h_step_33878 hs1 hsS h_step_52458 hRS hR' h_step_48966 aux_sym_8683
  have h3 := zmod_lem_33 (Q := Sum.elim q qx) (fun s => (h_step_26214 s).toAuxStruct302)
  have eL : (AuxStruct302.aux_decl_151 fun i => (h_step_26214 (Sum.inl i)).toAuxStruct302 : AuxStruct302 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (AuxStruct302.aux_decl_151 fun i => (h_step_49150 i).toAuxStruct302 : AuxStruct302 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg AuxStruct302.aux_decl_151 (funext fun i => h_step_32273 i)
  have aux_sym_3783 : (AuxStruct302.aux_decl_151 fun i => (h_step_26214 (Sum.inr i)).toAuxStruct302 : AuxStruct302 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (AuxStruct302.aux_decl_151 fun i => (h_step_44586 i).toAuxStruct302 : AuxStruct302 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg AuxStruct302.aux_decl_151 (funext fun i => h_step_36850 i)
  refine ⟨⟨h_step_26214, fun s => ?_, aux_sym_7357.auxDef_6047 θ qx u, aux_lem_9576 _ h_step_32952, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact h_step_54164 i
    | inr i => exact h_step_12998 i
  · have a1 := aux_sym_7087.aux_sym_254 (aux_sym_1256.aux_lem_18682 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := aux_sym_7087.aux_sym_254 (aux_sym_1256.aux_lem_18682 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h_step_26491 X hX
    have a3 := h3 X hX
    rw [eL, aux_sym_3783] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact sqrt_le_lem_41 (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end aux_sym_10207.AuxNs200.AuxNs3225
