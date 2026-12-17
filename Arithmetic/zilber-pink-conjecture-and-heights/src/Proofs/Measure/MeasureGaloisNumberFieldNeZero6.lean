module
public import Proofs.Measure.MeasureGaloisNumberField335
public import Proofs.Galois.GaloisNumberFieldLogEqZero2
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs110
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753}

theorem aux_ne_zero_lem_553 (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : aux_sym_3147 α ≠ 0 := NeZero.ne _
  have h2 : aux_sym_9753 ≠ 0 := NeZero.ne _
  rw [D.fld_1219 α] at h1
  rw [D.fld_713 α] at h2
  simp only [aux_sym_7425.M, aux_sym_7425.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem aux_ne_zero_lem_322 : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.fld_1641
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.aux_sym_5686]) c
  linarith

open Classical in
theorem log_card_le_lem_49 (hX : AuxNs2909 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ i : κ × Fin D.N, D.aux_sym_4639 i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) ≤
      aux_sym_2836 (D.ν X) (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) +
        aux_sym_2836 (D.ν X) (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.fld_2853.fld_2322.ne'⟩
  haveI : NeZero D.v₁ := ⟨aux_ne_zero_lem_322 D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(aux_ne_zero_lem_553 D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(aux_ne_zero_lem_553 D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (aux_ne_zero_lem_322 D) (aux_ne_zero_lem_553 D α).2⟩
  have h_step_290 : ∀ α, aux_sym_3147 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.fld_1219 α]; simp only [aux_sym_7425.M, aux_sym_7425.N₀]; ring
  have h_step_40234 : ∀ α, aux_sym_9753 = aux_sym_3147 α * D.v' α := D.fld_713
  have h_step_36681 := aux_iff_lem_1763.mp hX
  have aux_sym_5181 : ∀ α (x y : aux_sym_8728 w.D aux_sym_9753),
      auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) x = auxDef_7646 w.m0 (D.M α) (D.v₁ * D.v' α) y →
      zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) x = zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) y ∧
        auxDef_9061 (aux_sym_3147 α) (D.v' α) x = auxDef_9061 (aux_sym_3147 α) (D.v' α) y := by
    intro α x y hxy
    have h := aux_lem_11805 (D := w.D) (h_step_290 α) (h_step_40234 α)
    have h' : Setoid.ker (fun x : aux_sym_8728 w.D aux_sym_9753 =>
        (zmodDef_25 w.m0 (D.M α) D.v₁ (aux_sym_3147 α) x, auxDef_9061 (aux_sym_3147 α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, AuxNs2909 fun o => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o) := fun i =>
    aux_sym_10511 (aux_lem_26697 (h_step_290 i.1) (h_step_40234 i.1) (h_step_36681.1 i))
  have h_step_26491 : ∀ i : κ × Fin D.N, AuxNs2909 fun o => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o) := fun i =>
    aux_sym_10511 (aux_lem_22991 (h_step_290 i.1) (h_step_40234 i.1) (h_step_36681.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.aux_sym_1782 α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × aux_sym_8728 w.D w.m0)) := by
    intro α
    have e : Nat.card (D.aux_sym_1782 α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × aux_sym_8728 w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [aux_sym_7425.aux_sym_1782, aux_sym_8728, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have aux_sym_5421 : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, aux_sym_1797 → Γ i), AuxNs2970 Z → (∀ i, Loc (Z i)) →
      (∀ i, auxDef_10189 (D.auxDef_2719 X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : aux_sym_360 L),
      ∑ i, t i * Real.log (Nat.card (D.aux_sym_1782 i.1)) ≤
        (w.aux_sym_195 p).b (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o))
            ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W Z fun i => (t i).toNNReal)) +
          (w.aux_sym_195 p).b (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o))
            ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z aux_sym_5944 hL hR t p
    have hT := AuxNs3481.log_card_le_lem_92 w.toAuxStruct6 Z (fun i => (t i).toNNReal) aux_sym_5944 hL
      (A := fun i o => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (aux_sym_5181 i.1 _ _ (hR i o o' h)).2) p
    have hC := AuxNs3481.log_card_le_lem_92 w.toAuxStruct6 Z (fun i => (t i).toNNReal) aux_sym_5944 hL
      (A := fun i o => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) h_step_26491
      (fun i o o' h => (aux_sym_5181 i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have h_step_16059 : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.aux_sym_4639 i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) ≤
      (w.aux_sym_195 p).b (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) ((w.aux_sym_195 p).aux_sym_344 (D.auxDef_9225 X p)) +
        (w.aux_sym_195 p).b (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o))
          ((w.aux_sym_195 p).aux_sym_344 (D.auxDef_9225 X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have aux_sym_5944 : AuxNs2970 (D.auxDef_8531 X p) := aux_sym_9833.AuxNs2970.aux_lem_11121 h_step_36681.2 fun i o o' h => by
        simp only [aux_sym_7425.auxDef_8531, aux_sym_7425.auxDef_673, aux_sym_7425.auxDef_2719, AuxNs1686.algHomDef_175, h]
      have hR : ∀ i, auxDef_10189 (D.auxDef_2719 X i) (D.auxDef_8531 X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.auxDef_9225 X p = aux_sym_4646 w.W (D.auxDef_8531 X p) fun i => (D.aux_sym_4639 i.1 p).toNNReal := by
        simp only [aux_sym_7425.auxDef_9225, aux_sym_7425.aux_sym_4639, hPs, if_true]
      rw [ht]
      exact aux_sym_5421 _ aux_sym_5944 aux_sym_5944.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have aux_sym_5944 : AuxNs2970 (D.auxDef_7190 X) := aux_sym_9833.AuxNs2970.aux_lem_11121 h_step_36681.2 fun i o o' h => by
        simp only [aux_sym_7425.auxDef_7190, aux_sym_7425.auxDef_673, aux_sym_7425.auxDef_2719, AuxNs1686.algHomDef_175, h]
      have hR : ∀ i, auxDef_10189 (D.auxDef_2719 X i) (D.auxDef_7190 X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.auxDef_9225 X p = aux_sym_4646 w.W (D.auxDef_7190 X) fun i => (D.aux_sym_4639 i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.aux_sym_4639 i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [aux_sym_7425.aux_sym_4639, hPs, hP₂]
        rw [e, aux_sym_9833.eq_of_nnreal_lem_318, aux_sym_9833.aux_eq_lem_4154 w.W aux_sym_5944 aux_sym_5944.1]
        simp only [aux_sym_7425.auxDef_9225, hPs, if_false, aux_sym_7425.aux_sym_3981]
      rw [ht]
      exact aux_sym_5421 _ aux_sym_5944 aux_sym_5944.1 hR _ p
  have hwt : ∀ p : aux_sym_360 L, 0 ≤ w.logCardDef_9 p := fun p => by
    unfold Ext.logCardDef_9
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, aux_sym_2836 (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * (w.aux_sym_195 p).b y ((w.aux_sym_195 p).aux_sym_344 (D.auxDef_9225 X p)) := by
    intro y
    unfold aux_sym_2836
    rw [aux_sym_7425.ν, eq_of_finset_lem_71]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [eq_of_finset_lem_337 _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h_step_16059 p hp) (hwt p)

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs110
