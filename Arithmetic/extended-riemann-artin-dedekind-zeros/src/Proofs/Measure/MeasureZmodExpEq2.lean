module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.ZMod.Zmod
public import Proofs.General.NnrealEq12
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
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

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem eq_of_nnreal_lem_252 (K : σ → aux_sym_2427) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (nnrealDef_87 θ K α).aux_sym_3831 h η = fun m μ => min (aux_sym_9581 h η K α m μ) θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_87, aux_sym_9581]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem eq_of_nnreal_lem_530 {K P : σ → aux_sym_2427} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).aux_sym_3831 h η = fun m μ => aux_sym_9581 h η K α m μ - θ := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, aux_sym_9581]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem of_nnreal_lem_491 {K : σ → aux_sym_2427} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).AuxNs149 m k₀ k₁) (α : σ) :
    (nnrealDef_87 θ K α).AuxNs149 m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_87]
    exact min_le_min_right θ (ha k hij)
  · simp only [nnrealDef_87]
    exact (min_le_left _ _).trans (hle j k)
  · simp [nnrealDef_87, hz j k hj]
  · refine hs j k fun h0 => aux_sym_8036 ?_
    simp [nnrealDef_87, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem log_le_lem_170 {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_10141 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_53901 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log aux_sym_4786]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have aux_sym_4735 : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have aux_sym_2947 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_step_14317 : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have h_step_49364 : lo ≤ L := le_max_left _ _
  have h_step_14704 : 0 ≤ L := le_trans (by linarith) h_step_14317
  have h_step_34010 : 1 ≤ Real.exp L := Real.one_le_exp h_step_14704
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [h_step_51167 α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log aux_sym_2439, h_step_53901]
      _ ≤ Real.exp L := Real.exp_le_exp.2 h_step_14317
      _ ≤ _ := aux_sym_4735
  · calc lo ≤ L := h_step_49364
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) aux_sym_4735
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) aux_sym_4735) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem eq_of_nnreal_lem_529 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.AuxNs3805 sc Q a) : (hab ▸ J : w.AuxNs3805 sc Q b).toAuxStruct96.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 := by
  subst hab
  rfl

private def auxDef_3926 (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem of_zmod_lem_34 {w : aux_sym_9833.AuxNs1686} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, AuxStruct302 w (ZMod (Q s))) (hN : ∀ s (X : aux_sym_1797 → ZMod (Q s)), AuxNs2909 X → AuxNs3846 ((F s).Y X))
    {y : AuxStruct302 w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 F) y δ) :
    Le (zmodDef_280 (Q := fun i => Q (Sum.inr i)) (P := P)) (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)) y δ := by
  classical
  have h_step_8060 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => zmodDef_280 (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [zmodDef_280] at this
      exact add_right_cancel this
    · funext i
      simp [zmodDef_280]
  have h_step_24582 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (zmodDef_280 (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have h_step_20153 : ∀ d, Function.Bijective fun a => act' a d := fun d => (h_step_8060 d).prodMap (h_step_24582 d)
  have hcomm : ∀ a d, auxDef_3926 Q (act' a d) = zmodDef_292 (auxDef_3926 Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := MeasureDistNs.aux_lem_13668 h (aux_sym_1256.aux_lem_18682 (auxDef_3926 Q)) h_step_20153 hcomm
  have h3 := aux_lem_14883 (h_step_36240 := zmodDef_280 (Q := fun i => Q (Sum.inr i)) (P := P)) h_step_8060 (fun _ _ => rfl) h2
  have h4 : aux_sym_7087 (push (aux_sym_254 (auxDef_3926 Q) (aux_sym_1256.aux_lem_18682 (auxDef_3926 Q)) (AuxStruct302.aux_decl_151 F)))
      (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, h_step_43301⟩ := aux_lem_9289 (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : AuxNs2909 (aux_sym_352 A U) := aux_sym_3104.2 ⟨hA, hU, h_step_43301.symm⟩
    rw [aux_eq_lem_14559 _ A U hAU]
    have aux_sym_5944 : AuxNs2909 fun o => auxDef_3926 Q (aux_sym_352 A U o) :=
      aux_sym_1069.aux_lem_17925 hAU (auxDef_3926 Q)
    have hZ' := (aux_iff_lem_1763 (E := fun s o => auxDef_3926 Q (aux_sym_352 A U o) s)).1 aux_sym_5944
    obtain ⟨K, hK, hmem, hKN⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hZ'.2
      (x := fun s => (F s).Y fun o => auxDef_3926 Q (aux_sym_352 A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := finset_eq_lem_92 hK hmem
    have hL : (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)).Y U ∈ K := mem_of_finset_lem_32 hK _ fun i => hmem (Sum.inl i)
    have h_step_10251 := (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)).fix U hU
    have h_step_15481 := (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)).fix A hA
    have hY : (aux_sym_254 (auxDef_3926 Q) (aux_sym_1256.aux_lem_18682 (auxDef_3926 Q)) (AuxStruct302.aux_decl_151 F)).Y (aux_sym_352 A U) =
        (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)).Y U ⊞₂ (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, aux_eq_lem_2134 h_step_43301 (aux_sym_1069.aux_lem_22342 A) (hKN _ hL) h_step_10251 h_step_15481, AuxNs4126.aux_eq_lem_10327 h_step_15481,
      dist_self]
  simpa using aux_lem_9056 h3 h4

end Helpers

theorem zmod_log_le_lem_4 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₁ α) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ aux_sym_4890 / 10 ^ 9 →
    (∀ (aux_sym_10384 : σ → ℕ) [∀ i, NeZero (aux_sym_10384 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ aux_sym_10384 i) →
        (∀ i, lo ≤ Real.log (aux_sym_10384 i) ∧ Real.log (aux_sym_10384 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.AuxNs3805 sc (aux_sym_10384 i) (aux_sym_9581 h η P i),
          Le zmodDef_280 (AuxStruct302.aux_decl_151 fun i => (J i).toAuxStruct96.toAuxStruct302) (aux_sym_7357.auxDef_6047 θ qx u)
            ((δ + aux_sym_7357.aux_decl_302 sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s θ u
    hT _ hSup hK _ hP h_step_24697 h_step_37396 hKP _ hcard hUT hlo _ aux_sym_10234 h_step_51167 aux_sym_1439 h_step_14307 _ h_step_22324 _ h_step_19041 _ _ _ _ h_step_40959 _ _ _ _ _ _ _ _ _ _ aux_sym_10384 _ h_step_17065
    h_step_18397 J
  have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have aux_sym_5406 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ aux_sym_9572
  have h_step_43253 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_step_14307 α]
  have hp : ∀ α m μ, aux_sym_9581 h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [aux_sym_9581, aux_sym_2427.aux_sym_3831]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q' α) (aux_sym_9581 h η K α)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => min (aux_sym_9581 h η K α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) (fun m μ => aux_sym_9581 h η K α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) ((1 / 2 : ℝ≥0) • aux_sym_9581 h η K α)) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η K α + fun m μ => min (aux_sym_9581 h η K α m μ) θ))) ∧
        Nonempty (w.AuxNs3805 sc (Q' α) ((1 / 2 : ℝ≥0) • (aux_sym_9581 h η K α + fun m μ => aux_sym_9581 h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← eq_of_nnreal_lem_252 K θ h η α]
      exact (hSup _ (of_nnreal_lem_491 hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← eq_of_nnreal_lem_530 hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [aux_sym_9581]
      rw [← AuxNs259.aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_497]
      exact (hSup _ (AuxNs259.aux_sym_6797.aux_sym_3153.aux_sym_9189 (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [aux_sym_9581]
      rw [← AuxNs259.aux_sym_6797.aux_sym_3153.nnreal_lem_45]
      exact (hSup _ (AuxNs259.aux_sym_6797.aux_sym_3153.aux_sym_5584 (hK α) (AuxNs259.aux_sym_6797.aux_sym_3153.aux_sym_2432 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [aux_sym_9581]
      rw [← AuxNs259.aux_sym_6797.aux_sym_3153.nnreal_lem_21]
      exact (hSup _ (AuxNs259.aux_sym_6797.aux_sym_3153.aux_sym_5584 (hK α) (AuxNs259.aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (qx α) (fun m μ => aux_sym_9581 h η K α m μ - θ), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    rw [← eq_of_nnreal_lem_530 hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have h_step_27059 : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (aux_sym_5406 c)
        _ ≤ q₁' α := h_step_19041 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (aux_sym_5406 10)
        _ ≤ qx α := h_step_22324 α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (aux_sym_5406 10)
        _ ≤ q α := h_step_14307 α
    have l1 := Real.log_le_log hq3 h_step_27059
    have aux_sym_1247 := Real.log_le_log (hq3.trans_le h_step_27059) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((aux_sym_1439 α).trans l1) (by linarith [h_step_51167 α])
  have hA := aux_sym_7357.log_of_zmod_nnreal_lem hT hσ hUT h_step_37396 h_step_24697 hp h_step_43253 h_step_51167 u hex hcell h_step_40959
  obtain ⟨QL, h_step_53288, h_step_52295⟩ := log_le_lem_170 h_step_53901 hlo h_step_51167
  have h_step_37630 := hex QL (fun i => (h_step_52295 i).1) (fun i => ⟨(h_step_52295 i).2.1, by linarith [(h_step_52295 i).2.2]⟩)
  have hPe : ∀ i, aux_sym_9581 h η P i = fun m μ => aux_sym_9581 h η K i m μ - θ := fun i => eq_of_nnreal_lem_530 hKP h η i
  let h_step_14245 : ∀ i, w.AuxNs3805 sc (aux_sym_10384 i) (fun m μ => aux_sym_9581 h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.AuxNs3805 sc (Sum.elim QL aux_sym_10384 s) (Sum.elim (fun α m μ => min (aux_sym_9581 h η K α m μ) θ)
      (fun α m μ => aux_sym_9581 h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (h_step_37630 i).2.1.some
    | Sum.inr i => h_step_14245 i
  have h1 := hA (Sum.elim QL aux_sym_10384)
    (fun s => match s with
      | Sum.inl i => (h_step_52295 i).1
      | Sum.inr i => h_step_17065 i)
    (fun s => match s with
      | Sum.inl i => (h_step_52295 i).2
      | Sum.inr i => h_step_18397 i) J'
  have hN : ∀ s (X : aux_sym_1797 → ZMod (Sum.elim QL aux_sym_10384 s)), AuxNs2909 X → AuxNs3846 ((J' s).toAuxStruct96.toAuxStruct302.Y X) := by
    intro s X hX
    exact aux_lem_17726 ((J' s).toAuxStruct96.toAuxStruct302.mean X hX)
  have h2 := of_zmod_lem_34 (fun s => (J' s).toAuxStruct96.toAuxStruct302) hN h1
  have aux_sym_9871 : (fun i => (J' (Sum.inr i)).toAuxStruct96.toAuxStruct302) = fun i => (J i).toAuxStruct96.toAuxStruct302 :=
    funext fun i => eq_of_nnreal_lem_529 (hPe i) (J i)
  rw [aux_sym_9871] at h2
  refine aux_lem_29511 h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have aux_sym_4030 : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  linarith

end aux_sym_10207.AuxNs200.AuxNs3225
