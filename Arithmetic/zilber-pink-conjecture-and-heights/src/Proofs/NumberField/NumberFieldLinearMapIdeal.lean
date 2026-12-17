module
public import Proofs.NumberField.NumberFieldSubmoduleIdeal5

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace aux_sym_9833.Field
namespace AuxNs2298

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def auxDef_7606 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q aux_sym_10647 : ℕ} (x : aux_sym_8728 D q) (y : aux_sym_8728 D aux_sym_10647) : 𝓞 L :=
  aux_sym_1850 b x - π * aux_sym_1850 b y

def auxDef_15 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q aux_sym_10647 : ℕ} (x : aux_sym_8728 D q)
    (y : aux_sym_8728 D aux_sym_10647) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (auxDef_7606 b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (auxDef_7606 b π x y))

def idealDef_112 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω aux_sym_10647 t : ℕ) {q : ℕ} (x : aux_sym_8728 D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → aux_sym_1850 b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      aux_sym_1850 b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < aux_sym_10647

namespace NumberFieldLinearMapNs

theorem aux_iff_lem_957 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ finsetDef_272 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold finsetDef_272
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem aux_iff_lem_82 {r v Ω : ℤ} (h_step_54887 : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) h_step_54887).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ h_step_54887.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem aux_le_lem_7457 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ finsetDef_86 b u := by
  have h : (b.repr u j).natAbs ≤ finsetDef_86 b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem aux_le_lem_511 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : finsetDef_86 b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem aux_eq_lem_10756 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {aux_sym_10647 : ℕ} [NeZero aux_sym_10647] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < aux_sym_10647) : aux_sym_1850 b (zmodDef_268 b aux_sym_10647 w) = w := by
  refine b.ext_elem fun j => ?_
  rw [aux_eq_lem_9834]
  simp only [zmodDef_268]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem finset_card_lem_11 {aux_sym_10647 : ℕ} [NeZero aux_sym_10647] (j : D) (S : Finset (ZMod aux_sym_10647)) :
    (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => y j ∈ S).card * aux_sym_10647 = S.card * aux_sym_10647 ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod aux_sym_10647))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod aux_sym_10647))) j S k).card =
      if k = j then S.card else aux_sym_10647 := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem zmod_finset_le_lem_22 (aux_sym_10647 : ℕ) [NeZero aux_sym_10647] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod aux_sym_10647)).filter fun k => (k.val : ℝ) < r ∨ (aux_sym_10647 : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have aux_sym_3668 : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod aux_sym_10647)).filter
      fun k => (k.val : ℝ) < r ∨ (aux_sym_10647 : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (aux_sym_10647 - m) aux_sym_10647 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h aux_sym_3668
      exact_mod_cast this
    · right
      have h' : (aux_sym_10647 : ℝ) ≤ k.val + m := by linarith
      have h'' : aux_sym_10647 ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective aux_sym_10647)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (aux_sym_10647 - m) aux_sym_10647)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod aux_sym_10647)).filter
      fun k => (k.val : ℝ) < r ∨ (aux_sym_10647 : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod aux_sym_10647)).filter
      fun k => (k.val : ℝ) < r ∨ (aux_sym_10647 : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end NumberFieldLinearMapNs

theorem of_number_field_ideal_lem_4 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : AuxNs2825 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_step_32601 : 𝔫 ≠ ⊥) (h_step_42977 : 𝔫 ≤ Ideal.span {π}) {aux_sym_3464 : ℝ}
    (h_step_11261 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ aux_sym_3464) (h_step_35570 : 1 ≤ aux_sym_3464) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_step_1966 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * aux_sym_3464 ≤ t) (h_step_40307 : 2 * t < Ω) {q aux_sym_10647 : ℕ} [NeZero aux_sym_10647] (x : aux_sym_8728 D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let h_step_47306 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ h_step_47306 ∧
      (∀ l, idealDef_112 b π 𝔫 Ω aux_sym_10647 t x l →
        s ≤ (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => auxDef_15 b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => auxDef_15 b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ h_step_47306) ∧
      (((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 =>
          ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 * (aux_sym_10647 : ℝ) ^ Fintype.card D := by
  intro s h_step_47306
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have aux_sym_6804 : Ideal.absNorm 𝔫 ≠ 0 := fun h => h_step_32601 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero aux_sym_6804
  have h_step_54887 : 0 < Ω := by omega
  have h_step_53185 : (0 : ℤ) < Ω := by exact_mod_cast h_step_54887
  have h_step_16669 : (2 : ℝ) * t < Ω := by exact_mod_cast h_step_40307
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_step_41517 : aux_sym_3464 ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left h_step_11261 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have h_step_41961 : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ aux_sym_9449 (by linarith) k
    have h_step_5159 : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have aux_sym_1323 := mul_le_mul_of_nonneg_right p2 aux_sym_9449
    have aux_sym_1492 := mul_le_mul_of_nonneg_right p1 hB0
    have aux_sym_4257 : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) h_step_5159
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ h_step_47306 := by
    have h_step_37102 : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ h_step_47306 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold idealDef_112 at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => auxDef_15 b π 𝔫 Ω x y = (v, a)).card =
        ((finsetDef_272 b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => auxDef_7606 b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [auxDef_15, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(NumberFieldLinearMapNs.aux_iff_lem_957 b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (NumberFieldLinearMapNs.aux_iff_lem_82 h_step_53185).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro aux_sym_2778 _ y2 _ h
        simp only [auxDef_7606] at h
        have h' : π * aux_sym_1850 b aux_sym_2778 = π * aux_sym_1850 b y2 := by linear_combination -h
        exact aux_injective_lem_133 b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have aux_sym_903 := (NumberFieldLinearMapNs.aux_iff_lem_957 b _ Ω z).mp hz'.1
        beta_reduce at aux_sym_903
        have aux_sym_1068 : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z aux_sym_1068)
        have hw' : aux_sym_1850 b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(aux_sym_903 j).1], by linarith [(aux_sym_903 j).2]⟩) hw'
        have h_step_24935 : auxDef_7606 b π x (zmodDef_268 b aux_sym_10647 w) = z := by
          rw [auxDef_7606, NumberFieldLinearMapNs.aux_eq_lem_10756 b w hwb]
          linear_combination hw'
        refine ⟨zmodDef_268 b aux_sym_10647 w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), h_step_24935⟩
        simp only [auxDef_15, h_step_24935]
        refine Prod.ext (funext fun j => (NumberFieldLinearMapNs.aux_iff_lem_82 h_step_53185).mpr (aux_sym_903 j)) aux_sym_1068
    rw [key]
    have aux_sym_10764 := hb.ideal_card_le_lem_3 h_step_32601 a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.ideal_card_le_lem_4 h_step_32601 a' (fun j => (Ω : ℤ) * v j) Ω t hct h_step_40307.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr aux_sym_10764⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have h_step_33670 : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨aux_sym_5898, h_step_43592⟩ : ∃ aux_sym_5898 : Finset (ZMod aux_sym_10647), aux_sym_5898 = (Finset.univ : Finset (ZMod aux_sym_10647)).filter
        fun k => (k.val : ℝ) < r ∨ (aux_sym_10647 : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have h_step_21078 : ∀ y : aux_sym_8728 D aux_sym_10647, ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y) → ∃ j, y j ∈ aux_sym_5898 := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold idealDef_112
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [auxDef_15] at hz
        have h2 := h_step_42977 (Ideal.Quotient.eq.mp hz)
        have e : aux_sym_1850 b x - z = π * aux_sym_1850 b y - (z - auxDef_7606 b π x y) := by simp only [auxDef_7606]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [auxDef_15] at hz
        have hmul : π * (w - aux_sym_1850 b y) = auxDef_7606 b π x y - z := by
          simp only [auxDef_7606]
          linear_combination -hw
        have aux_sym_7077 := hb.le_of_number_field_lem_90 hπ h_step_1966 hmul
        have h_step_18726 : finsetDef_86 b (auxDef_7606 b π x y - z) ≤ Ω + t := by
          refine NumberFieldLinearMapNs.aux_le_lem_511 b _ _ fun k => ?_
          have aux_sym_6640 := (NumberFieldLinearMapNs.aux_iff_lem_82 h_step_53185 (r := b.repr (auxDef_7606 b π x y) k)).mp rfl
          have aux_sym_969 := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [aux_sym_6640.1, aux_sym_6640.2, aux_sym_969.1, aux_sym_969.2]
        have h_step_19906 : (finsetDef_86 b (auxDef_7606 b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast h_step_18726
        have h_step_18983 : (finsetDef_86 b (w - aux_sym_1850 b y) : ℝ) ≤ r := by
          rw [hr]
          calc (finsetDef_86 b (w - aux_sym_1850 b y) : ℝ) ≤ c ^ 3 * R * finsetDef_86 b (auxDef_7606 b π x y - z) := aux_sym_7077
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left h_step_19906 (by positivity)
        have hj := (NumberFieldLinearMapNs.aux_le_lem_7457 b (w - aux_sym_1850 b y) j).trans h_step_18983
        rw [map_sub, Finsupp.sub_apply, aux_eq_lem_9834] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [h_step_43592, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (aux_sym_10647 : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 =>
        ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => y j ∈ aux_sym_5898 := by
      intro y hy
      obtain ⟨j, hj⟩ := h_step_21078 y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_step_30864 : (0 : ℝ) < aux_sym_10647 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_10647)
    have hcol : ∀ j, ((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => y j ∈ aux_sym_5898).card : ℝ) =
        aux_sym_5898.card * (aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647 := by
      intro j
      rw [eq_div_iff h_step_30864.ne']
      exact_mod_cast NumberFieldLinearMapNs.finset_card_lem_11 j aux_sym_5898
    have hSc : (aux_sym_5898.card : ℝ) ≤ 2 * r + 2 := by
      rw [h_step_43592]
      exact NumberFieldLinearMapNs.zmod_finset_le_lem_22 aux_sym_10647 hr0
    have hsum : (((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 =>
        ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (aux_sym_5898.card * (aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647) := by
      calc (((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 =>
            ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 => y j ∈ aux_sym_5898).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (aux_sym_5898.card * (aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647 := by positivity
    have h_step_8279 : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left h_step_33670 (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * aux_sym_5898.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * aux_sym_5898.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : aux_sym_8728 D aux_sym_10647 =>
          ¬ idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (aux_sym_5898.card * (aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647) := hsum
      _ = (Fintype.card D * aux_sym_5898.card) * ((aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((aux_sym_10647 : ℝ) ^ Fintype.card D / aux_sym_10647) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / aux_sym_10647 * (aux_sym_10647 : ℝ) ^ Fintype.card D := by ring

end AuxNs2298
end aux_sym_9833.Field
