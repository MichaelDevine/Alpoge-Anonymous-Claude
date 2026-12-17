module
public import Proofs.Galois.GaloisNumberFieldAlgHomLe66

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field GaloisNumberFieldNs26

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

def zmodDef_16 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (V₀ : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2))
    (H : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D ST.h) (Lt : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) :
    aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def nnrealDef_171 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (s₀ : ℝ≥0) (G : aux_sym_1797 → ST.AuxNs4832) : w.W.M.F :=
  (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • aux_sym_9505 w.W G

def auxDef_1282 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) : ℝ :=
  aux_sym_2300 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.aux_sym_5316.τ) ST.aux_sym_5316.T

private theorem aux_lem_24835 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) {G : aux_sym_1797 → ST.AuxNs4832} (hG : AuxNs2909 G) :
    (AuxNs2909 fun ω α => (G ω).1 α) ∧
      AuxNs2909 fun ω α => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.AuxNs4832 →
      (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α)) × ((∀ α, aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, aux_sym_8728 w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_step_28323⟩ := he
      subst hu h_step_28323
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have aux_sym_2075 := congrArg (· / ST.D α) e1
        have aux_sym_3024 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at aux_sym_2075
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at aux_sym_3024
        have aux_sym_6589 := ZMod.val_injective _ aux_sym_2075
        exact ⟨add_right_cancel aux_sym_6589, ZMod.val_injective _ aux_sym_3024⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [AuxNs4477.AuxNs4832, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := aux_sym_1069.aux_lem_17925 hG (Equiv.ofBijective f hfb)
  exact ⟨aux_sym_1069.aux_sym_9113 hf, aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 hf)⟩

theorem of_nnreal_lem_212 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (nnrealDef_171 ST s₀) ∧ ∀ G : aux_sym_1797 → ST.AuxNs4832, AuxNs2909 G → AuxNs3846 (nnrealDef_171 ST s₀ G) ∧ aux_sym_34 G (nnrealDef_171 ST s₀ G) := by
  refine ⟨fun aux_sym_8744 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
    have e1 := AuxNs1686.of_nnreal_lem_138 w ST.aux_sym_2264 (fun α => (s α).toNNReal) aux_sym_8744 (fun ω α => (G ω).1 α) hu
    have e2 := AuxNs1686.of_nnreal_lem_138 w ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_8744
      (fun ω α => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold nnrealDef_171
    rw [aux_sym_5795, aux_sym_5795, smul_comm aux_sym_8744 s₀, aux_sym_7913 aux_sym_8744 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
    have hC := w.toAuxStruct6.toExt.aux_lem_1820
    refine ⟨?_, ?_⟩
    · unfold nnrealDef_171
      exact hC.2.1 _ _ (hC.2.1 _ _ (AuxNs1686.of_nnreal_lem_455 w _ _ hu) (AuxNs1686.of_nnreal_lem_455 w _ _ hy))
        (hC.2.2 _ _ (aux_lem_13361 hG.1))
    · unfold nnrealDef_171
      have h1 : aux_sym_34 G (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (AuxNs1686.of_nnreal_lem_291 w ST.aux_sym_2264 _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : aux_sym_34 G (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) fun α ω =>
          zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (AuxNs1686.of_nnreal_lem_291 w ST.aux_sym_1681 _ hy).mono fun ω ω' h => by funext α j; simp only [zmodDef_16, h]
      have h3 : aux_sym_34 G (s₀ • aux_sym_9505 w.W G) := (aux_lem_5172 G).1.smul _ _ (aux_sym_9660 hG.1)
      exact (aux_lem_5172 G).1.box _ ((aux_lem_5172 G).1.box _ h1 _ h2) _ h3

theorem le_of_log_nnreal_lem_3 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef J X) ≤ 3 * sc.T := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  have hc : ∀ α, AuxNs3846 ((J α).Y (X α)) ∧ aux_sym_34 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).aux_sym_3123 (X α) ((aux_iff_lem_1763.mp hX).1 α), (J α).fix (X α) ((aux_iff_lem_1763.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 (h := w.toAuxStruct6) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hsq : aux_sym_2804 (w.nnrealFinsetDef J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold AuxNs1686.nnrealFinsetDef
    rw [hn]
    calc ∑ α, aux_sym_2804 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := AuxNs1686.AuxNs3805.aux_sym_9458 w (J α) ((aux_iff_lem_1763.mp hX).1 α)
          have h0 := aux_sym_6881 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := aux_sym_6881 (w.nnrealFinsetDef J X)
  nlinarith

theorem card_le_of_log_nnreal_lem_2 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α)) (hU : AuxNs2909 fun ω α => U α ω)
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) (hY : AuxNs2909 fun ω α => Y α ω) :
    aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    le_of_card_lem_17 w (by linarith [log_le_lem_771 ST α]) (hq α)
  have hg : ∀ α (k : ℕ), integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ≤ 2 * z :=
    fun α k => (log_le_lem_351 ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨card_le_of_nnreal_lem_11 w ST.aux_sym_2264 hs' (fun α => hg α 0) U hU, card_le_of_nnreal_lem_11 w ST.aux_sym_1681 hs' (fun α => hg α 1) Y hY⟩

theorem finset_card_le_of_log_lem_3 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (h_step_12600 : ∀ α, 1 ≤ Ω α) {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)]
    [∀ α, Nonempty (h_step_2921 α)] [∀ α, DecidableEq (h_step_2921 α)] (aux_sym_6589 : ∀ α, Real.log (Fintype.card (h_step_2921 α)) ≤ z)
    (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (G : aux_sym_1797 → ST.AuxNs4832)
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G)) :
    aux_sym_2804 ((aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (fun o => X o α) ω), auxDef_12181 (Ω α) (X ω α), Rx ω α))) ⊞₂
            nnrealDef_171 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      aux_sym_2804 (nnrealDef_171 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : AuxNs2909 G := aux_sym_1069.aux_sym_10511 hU
  have hXR : AuxNs2909 (aux_sym_352 X Rx) := aux_sym_1069.aux_sym_9113 hU
  obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
  obtain ⟨ha, hb⟩ := card_le_of_log_nnreal_lem_2 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := card_le_of_log_lem_2 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : aux_sym_2804 (aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (fun o => X o α) ω), auxDef_12181 (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    finset_card_le_of_log_lem w hq aux_sym_6589 hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) pr.1), auxDef_12181 (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_step_49918 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_step_37392 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : aux_sym_2804 (nnrealDef_171 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold nnrealDef_171
    have e1 := aux_le_lem_1798
      (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • aux_sym_9505 w.W G)
    have e2 := aux_le_lem_1798 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [aux_eq_lem_14871] at e1
    rw [h2] at ha hb
    have aux_sym_7858 : (s₀ : ℝ) * aux_sym_2804 (aux_sym_9505 w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_step_37392
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_step_37392 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have aux_sym_755 := aux_le_lem_1798 (aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (fun o => X o α) ω), auxDef_12181 (Ω α) (X ω α), Rx ω α)))
    (nnrealDef_171 ST s₀ G)
  linarith

end aux_sym_9833.Field.AuxNs305
