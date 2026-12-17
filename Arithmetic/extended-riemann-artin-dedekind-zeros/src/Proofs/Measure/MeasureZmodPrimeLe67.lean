module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodDist4
public import Proofs.Measure.MeasureSqrtNnrealEq
public import Proofs.ZMod.ZmodLogNnrealLe
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasurableMeasureIntegrable81
public import Proofs.Measure.MeasureZmodNnreal5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs113

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

private theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem sum_le_lem_379 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem aux_lem_16327 {Γ Δ : Type} (f : Γ → Δ) (Z : aux_sym_1797 → Γ) : auxDef_10189 (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem aux_injective_lem_134 {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ) : Function.Injective (aux_sym_8068 e) := by
  rintro (a | a) (b | b) h <;> simp only [aux_sym_8068, Sum.elim_inl, Sum.elim_inr, aux_sym_6449.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem aux_le_lem_8075 {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (h_step_48542 : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_3134 : 0 < T ^ c := by positivity
  have h_step_34756 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_9572 h_step_48542
  rw [← div_eq_mul_inv, div_le_iff₀ h_step_3134]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem finset_eq_of_zmod_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {aux_sym_10005 : aux_sym_1797 → ι → ZMod m} (h_step_4305 : AuxNs2909 aux_sym_10005) :
    aux_sym_9505 W aux_sym_10005 = aux_sym_4518 Finset.univ fun x => aux_sym_9505 W (fun o => aux_sym_10005 o x) := by
  obtain ⟨hu, hI⟩ := (aux_iff_lem_1763 (E := fun x o => aux_sym_10005 o x)).1 h_step_4305
  have h := aux_eq_lem_4154 W hI fun x => (hu x).1
  simp only [aux_sym_9833.aux_sym_4646, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem zmod_dist_le_lem_3 {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {aux_sym_5249 : aux_sym_1797 → ∀ x, ZMod (N' x)} {aux_sym_9652 : aux_sym_1797 → ∀ x, ZMod (q x)} (hU : AuxNs2909 (aux_sym_352 aux_sym_5249 aux_sym_9652))
    {aux_sym_10005 : aux_sym_1797 → ι → ZMod m} (h_step_4305 : AuxNs2909 aux_sym_10005) {τ : ℝ}
    (hE : ∀ x, aux_sym_297 (fun o => aux_sym_10005 o x ≠ ((aux_sym_9652 o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ aux_sym_1143 : W.M.F, AuxNs3134 aux_sym_1143 ∧ dist (aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_9652)) (aux_sym_9505 W aux_sym_10005 ⊞₂ aux_sym_1143) ≤
      2 * aux_sym_406 (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * aux_sym_406 (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨h_step_18853, h_step_53770, h_step_50309⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_41180, Qh, h_step_4984, h_step_23585, h_step_45126⟩ := zmod_le_lem_13 (X := fun x o => aux_sym_9652 o x) h_step_53770 h_step_18853.1 h_step_50309.symm hm
  set F : aux_sym_1797 → ι → ZMod m := fun o x => h_step_41180 x o with h_step_29193
  set aux_sym_3604 : aux_sym_1797 → ∀ x, Fin (q x / m) := fun o x => Qh x o with h_step_28328
  let aux_sym_8635 : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_7463 : AuxNs2909 (aux_sym_352 F aux_sym_3604) := aux_sym_1069.aux_lem_17925 h_step_4984 aux_sym_8635
  have aux_sym_1538 := AuxStruct11.dist_log_le_of_zmod_lem_2 W h_step_53770 h_step_7463 h_step_45126 h₁
  have h_step_75 : Indep aux_sym_5249 (aux_sym_352 F aux_sym_3604) :=
    h_step_23585.symm.mono (aux_sym_1069.aux_lem_22342 aux_sym_5249) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have h_step_53085 : Indep F aux_sym_3604 := (aux_sym_3104.1 h_step_7463).2.2
  have h_step_33331 : Indep F (aux_sym_352 aux_sym_5249 aux_sym_3604) := (Indep.aux_lem_58 h_step_75 h_step_53085).2
  have h_step_4104 : Indep aux_sym_5249 aux_sym_3604 := h_step_75.mono (aux_sym_1069.aux_lem_22342 aux_sym_5249) (aux_sym_1069.aux_sym_2975 F aux_sym_3604)
  have h_step_38363 : Loc (aux_sym_352 aux_sym_5249 aux_sym_3604) := (aux_sym_3104.2 ⟨h_step_18853, aux_sym_1069.aux_sym_10511 h_step_7463, h_step_4104⟩).1
  have e1 : aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_9652) = aux_sym_9505 W aux_sym_5249 ⊞₂ aux_sym_9505 W aux_sym_9652 := (aux_sym_9780 (W := W) h_step_50309).1
  have e2 : aux_sym_9505 W aux_sym_5249 ⊞₂ aux_sym_9505 W (aux_sym_352 F aux_sym_3604) = aux_sym_9505 W F ⊞₂ aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604) := by
    rw [← (aux_sym_9780 (W := W) h_step_75).1, ← (aux_sym_9780 (W := W) h_step_33331).1]
    exact aux_eq_lem_12077 (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : aux_sym_297 (fun o => F o ≠ aux_sym_10005 o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (aux_le_lem_8408 fun o ho => Function.ne_iff.1 ho).trans ((sum_le_lem_379 _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := AuxStruct11.aux_le_lem_6000 (fun o => F o x) (fun o => ((aux_sym_9652 o x).val : ZMod m)) (fun o => aux_sym_10005 o x)
    have b : aux_sym_297 (fun o => F o x ≠ ((aux_sym_9652 o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      AuxStruct11.zmod_le_lem_37 (Z := aux_sym_9652) (F := F) (Q := aux_sym_3604) h_step_45126 x
    have c := hE x
    linarith
  have hr : ∀ Y : aux_sym_1797 → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have h_step_31128 : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (aux_sym_1069.aux_sym_9130 _) hFE
  have aux_sym_5488 := dist_log_le_lem_18 W (aux_sym_1069.aux_sym_9113 h_step_7463).1 h_step_4305.1 (hr F) (hr aux_sym_10005) h_step_31128 h₂ hFE
  refine ⟨aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604), aux_sym_34.aux_lem_32935 (aux_sym_9660 (W := W) h_step_38363) h_step_38363, ?_⟩
  calc dist (aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_9652)) (aux_sym_9505 W aux_sym_10005 ⊞₂ aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604))
      ≤ dist (aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_9652)) (aux_sym_9505 W aux_sym_5249 ⊞₂ aux_sym_9505 W (aux_sym_352 F aux_sym_3604)) +
        dist (aux_sym_9505 W aux_sym_5249 ⊞₂ aux_sym_9505 W (aux_sym_352 F aux_sym_3604)) (aux_sym_9505 W aux_sym_10005 ⊞₂ aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604)) := dist_triangle _ _ _
    _ ≤ (dist (aux_sym_9505 W aux_sym_5249) (aux_sym_9505 W aux_sym_5249) + dist (aux_sym_9505 W aux_sym_9652) (aux_sym_9505 W (aux_sym_352 F aux_sym_3604))) +
        (dist (aux_sym_9505 W F) (aux_sym_9505 W aux_sym_10005) + dist (aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604)) (aux_sym_9505 W (aux_sym_352 aux_sym_5249 aux_sym_3604))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact dist_lem_19 _ _ _ _
        · rw [e2]; exact dist_lem_19 _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add aux_sym_1538 aux_sym_5488

open Classical in
theorem zmod_prime_le_lem (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) →
          ∃ aux_sym_1143 : (w.core P).W'.M.F, AuxNs3134 aux_sym_1143 ∧
            dist (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')))
              ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
                (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ aux_sym_1143)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g h_step_4520 h_step_26254 Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hinj := aux_injective_lem_134 e
  set aux_sym_1942 : aux_sym_1797 → Box Q := fun o => zmodDef_292 (B' o) (Z o) with h_step_28211
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (zmodDef_292 V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl }
  have aux_sym_3777 : AuxNs2909 (aux_sym_352 aux_sym_1942 Z) := aux_sym_1069.aux_lem_17925 hU eqv
  obtain ⟨-, h_step_18853, h_step_55531⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_53770, -, h_step_10233⟩ := aux_sym_3104.1 aux_sym_3777
  have h_step_40506 : AuxNs2909 (zmodDef_73 e Z) := AuxNs214.MeasureZmodNs132.of_zmod_lem_233 N (aux_sym_8068 e) hinj (fun β o => Z o β) h_step_18853
  have h_step_12468 : AuxNs2909 (zmodDef_73 e aux_sym_1942) := AuxNs214.MeasureZmodNs132.of_zmod_lem_233 Q (aux_sym_8068 e) hinj (fun β o => aux_sym_1942 o β) h_step_53770
  have h_step_36170 : Indep (zmodDef_73 e Z) (zmodDef_73 e B') :=
    h_step_55531.symm.mono (fun ω ω' h => congrArg (fun z x => z (aux_sym_8068 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (aux_sym_8068 e x)) h)
  have h_step_8195 : Indep (zmodDef_73 e Z) (zmodDef_73 e aux_sym_1942) :=
    h_step_10233.symm.mono (fun ω ω' h => congrArg (fun z x => z (aux_sym_8068 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (aux_sym_8068 e x)) h)
  have h_step_40779 : AuxNs2909 (aux_sym_352 (zmodDef_73 e Z) (zmodDef_73 e aux_sym_1942)) := aux_sym_3104.2 ⟨h_step_40506, h_step_12468, h_step_8195⟩
  have h_step_49974 : aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B') =
      aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_73 e Z) (zmodDef_73 e aux_sym_1942)) := by
    rw [← (aux_sym_9780 (W := w.A.toAuxStruct53) h_step_36170).1]
    refine aux_eq_lem_12077 ?_ ?_
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [zmodDef_73, h_step_28211, zmodDef_292] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [zmodDef_73, h_step_28211, zmodDef_292] at e1 e2 ⊢
      rw [e1, e2]
  have h_step_12348 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ h_step_43816) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have h_step_13612 : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.aux_sym_1729
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr (show (1 : ℝ) ≤ sc.T from aux_sym_9572)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.fld_2523, h_step_4520.1.1]
  have h_step_45884 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_4520.2.2.2.1
    exact pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) c
  have h_step_29987 := aux_le_lem_8075 hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have h_step_19533 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_21827 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.aux_lem_2689 sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro h_step_7542 _ E hE
  have h_step_32314 := sc.aux_sym_7862 P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have h_step_29079 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le h_step_32314.2 _
  have h_step_40041 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.fld_981 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := h_step_29079
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_29079
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have aux_sym_1714 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact h_step_40041 α
  have h_step_30578 : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    have h_step_17208 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [h_step_40041 α]
    exact_mod_cast h2
  have h_step_39682 : ∑ x : Pl ⊕ h_step_43816, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (aux_sym_8068 e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_step_43816, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => aux_sym_1714 _
      _ = Fintype.card (Pl ⊕ h_step_43816) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right h_step_12348 h_step_21827
  have h_step_10244 : ∑ x : Pl ⊕ h_step_43816, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (aux_sym_8068 e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_step_43816, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [aux_sym_1714 (aux_sym_8068 e x)]
      _ = Fintype.card (Pl ⊕ h_step_43816) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right h_step_12348 (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have h_step_50981 := (aux_iff_lem_1763.1 hE.1).1
  have h_step_4305 : AuxNs2909 (fun o x => E (aux_sym_8068 e x) o) :=
    AuxNs214.MeasureZmodNs132.of_zmod_lem_233 (fun _ => (P : ℕ) ^ sc.n) (aux_sym_8068 e) hinj E hE.1
  have h_step_9502 : ∀ x, aux_sym_297 (fun o => (fun o x => E (aux_sym_8068 e x) o) o x ≠
      ((zmodDef_73 e aux_sym_1942 o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (aux_le_lem_8408 ?_) (hE.2 (aux_sym_8068 e x))
    intro o ho he
    apply ho
    show E (aux_sym_8068 e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨aux_sym_1143, aux_sym_5070, hdist⟩ := zmod_dist_le_lem_3 (w.core P).W' h_step_40779 h_step_4305 h_step_9502 (fun x => h_step_30578 _)
    (h_step_39682.trans (hs1.trans (h_step_29987.trans h_step_19533))) (h_step_10244.trans (h_step_29987.trans h_step_19533))
  refine ⟨aux_sym_1143, aux_sym_5070, ?_⟩
  rw [h_step_49974, aux_sym_9833.AuxNs1182.aux_eq_lem_11707 w P h_step_40779.1, ← (w.core P).aux_eq_lem_12468 h_step_40779.1, (w.core P).aux_lem_6748.dist_eq]
  have aux_sym_903 : aux_sym_4518 Finset.univ (Sum.elim
      (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      aux_sym_9505 (w.core P).W' (fun o x => E (aux_sym_8068 e x) o) := by
    rw [finset_eq_of_zmod_lem_2 _ h_step_4305]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← aux_sym_9833.AuxNs6085.eq_of_zmod_nnreal_lem_65 (w.sys P h_step_7542) w.aux_sym_545 (h_step_50981 (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← aux_sym_9833.AuxNs6085.eq_of_zmod_nnreal_lem_65 (w.sys P h_step_7542) w.aux_sym_545 (h_step_50981 (e (Sum.inr i))) 1, one_smul]; rfl
  rw [aux_sym_903]
  refine hdist.trans ?_
  have h_step_4953 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ aux_sym_9572 (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ aux_sym_9572 (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_step_55572 : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have aux_sym_10464 : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ aux_sym_4786.le hTS 2
  have h_step_23650 := (AuxStruct11.zmod_log_le_lem_3 h_step_12468 aux_sym_4786.le (fun x => (hcs.log_fld_21 _).trans (by linarith)) h_step_12348).2
  have h_step_27957 : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_32314.2) (Nat.cast_nonneg _)) sc.log_fld_46
  have h_step_269 := (AuxStruct11.zmod_log_le_lem_3 (q := fun _ : Pl ⊕ h_step_43816 => (P : ℕ) ^ sc.n) h_step_4305 aux_sym_4786.le (fun _ => h_step_27957) h_step_12348).2
  have aux_sym_6640 := AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun x _ => by positivity)
    (h_step_39682.trans (hs1.trans (h_step_29987.trans h_step_55572.symm.le))) (Real.log_natCast_nonneg _) (h_step_23650.trans aux_sym_10464)
  have aux_sym_969 := AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun x _ => by have := sc.aux_sym_3445; positivity)
    (h_step_10244.trans (h_step_29987.trans h_step_55572.symm.le)) (Real.log_natCast_nonneg _) (h_step_269.trans aux_sym_10464)
  have h_step_38964 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have h_step_12023 : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add aux_sym_6640 aux_sym_969
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs113
