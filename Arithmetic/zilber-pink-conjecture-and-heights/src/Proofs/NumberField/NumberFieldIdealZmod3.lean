module
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Finset.FinsetCardSumLe21
public import Proofs.NumberField.NumberFieldIdealZmod2
public import Proofs.General.AuxLeLemmas173
public import Proofs.Measure.MeasureZmodFinset7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def idealDef_99 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : aux_sym_8728 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b x), auxDef_12181 Ω x)

theorem of_number_field_ideal_lem {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : AuxNs2825 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_step_32601 : 𝔫 ≠ ⊥) (h_step_42977 : 𝔫 ≤ Ideal.span {π}) {aux_sym_3464 : ℝ}
    (h_step_11261 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ aux_sym_3464) (h_step_35570 : 1 ≤ aux_sym_3464) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_step_1966 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (h_step_54887 : 1 ≤ Ω)
    {q aux_sym_10647 : ℕ} [NeZero q] [NeZero aux_sym_10647] {X'' : aux_sym_1797 → aux_sym_8728 D q} {Y₀ : aux_sym_1797 → aux_sym_8728 D aux_sym_10647} (hU : AuxNs2909 (aux_sym_352 X'' Y₀)) :
    let X : aux_sym_1797 → aux_sym_8728 D q := fun ω => X'' ω - zmodDef_268 b q (π * aux_sym_1850 b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * aux_sym_10647 / q + R * ((Ω : ℝ) + aux_sym_3464) / aux_sym_10647 + aux_sym_3464 / Ω)
    ∃ (C : aux_sym_1797 → ℕ) (Y' : aux_sym_1797 → aux_sym_8728 D aux_sym_10647), auxDef_10189 C (aux_sym_352 X'' Y₀) ∧ Indep C X'' ∧ auxDef_10189 Y' (aux_sym_352 X Y₀) ∧
      auxDef_10189 Y₀ (aux_sym_352 X Y') ∧ AuxNs2909 (aux_sym_352 X Y') ∧
      ∃ (f : aux_sym_8728 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × aux_sym_8728 D aux_sym_10647)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × aux_sym_8728 D aux_sym_10647 → aux_sym_8728 D q × ℕ),
        aux_sym_297 (fun ω => f (X'' ω, C ω) ≠ (idealDef_99 b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        aux_sym_297 (fun ω => g (idealDef_99 b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have h_step_10879 : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) h_step_10879) hR
  have aux_sym_2439 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_44999 : 0 < aux_sym_10647 := Nat.pos_of_ne_zero (NeZero.ne aux_sym_10647)
  have h_step_7201 : Indep X'' Y₀ := (aux_sym_3104.1 hU).2.2
  have h_step_43715 : AuxNs2909 X'' := (aux_sym_3104.1 hU).1
  let e1 : aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 ≃ aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 :=
    { toFun := fun p => (p.1 - zmodDef_268 b q (π * aux_sym_1850 b p.2), p.2)
      invFun := fun p => (p.1 + zmodDef_268 b q (π * aux_sym_1850 b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_step_46012 : AuxNs2909 (aux_sym_352 X Y₀) := hU.comp (aux_lem_18682 e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * aux_sym_3464 ≤ t ∧ (t : ℝ) < c * aux_sym_3464 + 1 :=
    ⟨⌈c * aux_sym_3464⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases h_step_40307 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      AuxNs2298.aux_le_lem_4758 hc1 (by linarith) h_step_35570 ht' h_step_54887 (by omega) aux_sym_2439 h_step_44999
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      h_step_7201.symm.mono (fun _ _ _ => rfl) (aux_sym_1069.aux_lem_22342 X''),
      aux_sym_1069.aux_sym_2975 _ _, aux_sym_1069.aux_sym_2975 _ _, h_step_46012, fun _ => 0, fun _ => 0,
      (aux_sym_1069.aux_sym_607 _).trans h1, (aux_sym_1069.aux_sym_607 _).trans h1⟩
  obtain ⟨rep, hrep, h_step_28987⟩ := hb.aux_lem_93 h_step_32601
  have h_step_19015 : ∀ r, finsetDef_86 b (rep r) ≤ t := by
    intro r
    have h1 : (finsetDef_86 b (rep r) : ℝ) ≤ t :=
      (h_step_28987 r).trans ((mul_le_mul_of_nonneg_left h_step_11261 (by linarith)).trans ht)
    exact_mod_cast h1
  have h_step_26277 : (Fintype.card (aux_sym_8728 D aux_sym_10647) : ℝ) = (aux_sym_10647 : ℝ) ^ Fintype.card D := by
    simp [aux_sym_8728, Fintype.card_fun, ZMod.card]
  have h_step_28406 : ∀ x : aux_sym_8728 D q, ∃ (H : aux_sym_8728 D aux_sym_10647 → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : aux_sym_8728 D aux_sym_10647 ≃ Fin (Fintype.card (aux_sym_8728 D aux_sym_10647)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (AuxNs2298.idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (AuxNs2298.auxDef_15 b π 𝔫 Ω x y) ∧
          J (H y) = AuxNs2298.auxDef_15 b π 𝔫 Ω x y ∧ I (AuxNs2298.auxDef_15 b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (aux_sym_8728 D aux_sym_10647) := by
    intro x
    have hg := AuxNs2298.of_number_field_ideal_lem_4 hb hπ h_step_32601 h_step_42977 h_step_11261 h_step_35570 hR h_step_1966 ht h_step_40307 (aux_sym_10647 := aux_sym_10647) x
    dsimp only at hg
    obtain ⟨hs1, hsa, h_step_23817, h_step_21078⟩ := hg
    exact finset_card_le_lem_44 (AuxNs2298.auxDef_15 b π 𝔫 Ω x) (AuxNs2298.idealDef_112 b π 𝔫 Ω aux_sym_10647 t x) hs1 hsa h_step_23817
      (by rw [h_step_26277]; exact h_step_21078)
  choose H I J h_step_29811 h_step_35259 using h_step_28406
  choose E hE using h_step_29811
  let aux_sym_7858 : aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 ≃ aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 :=
    { toFun := fun p => (p.1, p.2 + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 ≃ aux_sym_8728 D q × Fin (Fintype.card (aux_sym_8728 D aux_sym_10647)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : aux_sym_1797 → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : aux_sym_1797 → aux_sym_8728 D aux_sym_10647 := fun ω => Y₀ ω + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π (X ω))
  have hW : aux_sym_297 (fun ω => aux_sym_1850 b (X ω) ≠ AuxNs2298.auxDef_7606 b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * aux_sym_10647⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * aux_sym_1850 b (Y₀ ω))) :=
      h_step_7201.mono (aux_sym_1069.aux_lem_22342 X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * aux_sym_1850 b (Y₀ ω)) = -(π * aux_sym_1850 b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, finsetDef_86 b (-(π * aux_sym_1850 b (Y₀ ω))) ≤ ⌊c ^ 3 * R * aux_sym_10647⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : finsetDef_86 b (-(π * aux_sym_1850 b (Y₀ ω))) = finsetDef_86 b (π * aux_sym_1850 b (Y₀ ω)) := by
        simp [finsetDef_86]
      rw [hneg]
      have h1 := hb.number_field_le_lem_8 π (aux_sym_1850 b (Y₀ ω))
      have h2 : (finsetDef_86 b (aux_sym_1850 b (Y₀ ω)) : ℝ) ≤ aux_sym_10647 := by exact_mod_cast (aux_lt_lem_1163 b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (AuxNs1826.aux_le_lem_8408 ?_) (card_le_lem_85 b h_step_43715 hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = auxDef_3892 b (X'' ω) (-(π * aux_sym_1850 b (Y₀ ω))) := by
      show X'' ω - zmodDef_268 b q (π * aux_sym_1850 b (Y₀ ω)) = X'' ω + zmodDef_268 b q (-(π * aux_sym_1850 b (Y₀ ω)))
      rw [← aux_eq_lem_477, ← aux_eq_lem_477, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [AuxNs2298.auxDef_7606, sub_eq_add_neg]
  have hF : aux_sym_297 (fun ω => ¬ (AuxNs2298.idealDef_112 b π 𝔫 Ω aux_sym_10647 t (X'' ω) (AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : aux_sym_8728 D q × aux_sym_8728 D aux_sym_10647 → Prop := fun p =>
      ¬ (AuxNs2298.idealDef_112 b π 𝔫 Ω aux_sym_10647 t p.1 (AuxNs2298.auxDef_15 b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = AuxNs2298.auxDef_15 b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (AuxNs2298.auxDef_15 b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := aux_sym_1069.aux_eq_lem_2616 hU P
    refine (le_of_eq hpr).trans ?_
    unfold aux_sym_10343.aux_sym_297
    have hp1 := Fintype.card_pos (α := aux_sym_8728 D q)
    have hp2 := Fintype.card_pos (α := aux_sym_8728 D aux_sym_10647)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : aux_sym_8728 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : aux_sym_8728 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : aux_sym_8728 D q, (2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (aux_sym_8728 D aux_sym_10647) :=
          Finset.sum_le_sum fun x _ => h_step_35259 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_7190 : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => h_step_32601 (Ideal.absNorm_eq_zero_iff.1 h))
  have h_step_8023 : aux_sym_297 _ ≤ τ₀ := (AuxNs1826.aux_le_lem_3054 _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact AuxNs2298.aux_le_lem_2934 hc1 hdc hR1 h_step_35570 h_step_7190 ht ht' h_step_40307 aux_sym_2439 h_step_44999))
  let f : aux_sym_8728 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × aux_sym_8728 D aux_sym_10647 := fun p =>
    (AuxNs2298.idealDef_109 (J p.1 p.2),
      zmodDef_268 b aux_sym_10647 (AuxNs2298.auxDef_5286 π (aux_sym_1850 b p.1 - AuxNs2298.aux_sym_161 b 𝔫 rep Ω (AuxNs2298.idealDef_109 (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × aux_sym_8728 D aux_sym_10647 → aux_sym_8728 D q × ℕ := fun p =>
    (zmodDef_268 b q (AuxNs2298.aux_sym_161 b 𝔫 rep Ω p.1 + π * aux_sym_1850 b p.2),
      I (zmodDef_268 b q (AuxNs2298.aux_sym_161 b 𝔫 rep Ω p.1 + π * aux_sym_1850 b p.2)) (AuxNs2298.idealDef_97 p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (AuxNs1826.aux_le_lem_8408 ?_) h_step_8023,
    le_trans (AuxNs1826.aux_le_lem_8408 ?_) h_step_8023⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have aux_sym_3777 : AuxNs2909 (aux_sym_352 X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (aux_lem_18682 Φ)
    refine (aux_sym_3104.1 aux_sym_3777).2.2.symm.mono ?_ (aux_sym_1069.aux_lem_22342 X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + zmodDef_268 b aux_sym_10647 (AuxNs2298.idealDef_113 b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (aux_lem_18682 e1)).comp (aux_lem_18682 aux_sym_7858)
  · intro ω aux_sym_8036
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, aux_sym_5952, hI⟩ := hc
    obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := AuxNs2298.eq_of_ideal_lem_12 b hπ h_step_42977 hrep h_step_19015 h_step_54887 (X'' ω) (Y₀ ω) hw
    apply aux_sym_8036
    show (AuxNs2298.idealDef_109 (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      zmodDef_268 b aux_sym_10647 (AuxNs2298.auxDef_5286 π (aux_sym_1850 b (X'' ω) -
        AuxNs2298.aux_sym_161 b 𝔫 rep Ω (AuxNs2298.idealDef_109 (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (idealDef_99 b 𝔫 Ω (X ω), Y' ω)
    rw [aux_sym_5952]
    exact Prod.ext aux_sym_1112 aux_sym_9946.symm
  · intro ω aux_sym_8036
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, aux_sym_5952, hI⟩ := hc
    obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := AuxNs2298.eq_of_ideal_lem_12 b hπ h_step_42977 hrep h_step_19015 h_step_54887 (X'' ω) (Y₀ ω) hw
    apply aux_sym_8036
    have hY' : Y' ω = zmodDef_268 b aux_sym_10647 (AuxNs2298.auxDef_5286 π (aux_sym_1850 b (X'' ω) -
        AuxNs2298.aux_sym_161 b 𝔫 rep Ω (AuxNs2298.idealDef_109 (AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := aux_sym_9946
    have hr : idealDef_99 b 𝔫 Ω (X ω) = AuxNs2298.idealDef_109 (AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω)) := aux_sym_1112.symm
    have hx : zmodDef_268 b q (AuxNs2298.aux_sym_161 b 𝔫 rep Ω (idealDef_99 b 𝔫 Ω (X ω)) + π * aux_sym_1850 b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact aux_sym_3185 hgd
    have hl : AuxNs2298.idealDef_97 (idealDef_99 b 𝔫 Ω (X ω)) = AuxNs2298.auxDef_15 b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (zmodDef_268 b q (AuxNs2298.aux_sym_161 b 𝔫 rep Ω (idealDef_99 b 𝔫 Ω (X ω)) + π * aux_sym_1850 b (Y' ω)),
      I (zmodDef_268 b q (AuxNs2298.aux_sym_161 b 𝔫 rep Ω (idealDef_99 b 𝔫 Ω (X ω)) + π * aux_sym_1850 b (Y' ω)))
        (AuxNs2298.idealDef_97 (idealDef_99 b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end aux_sym_9833.Field
