module
public import Proofs.MatrixLinear.FieldBoxMatrixLinearIff

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace AnalyticZeroFree.Field
namespace CoreArithmeticNs1298

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def idealDef_164 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q CoreArithmeticNs3878 : ℕ} (x : convexMeasureDef_696 D q) (y : convexMeasureDef_696 D CoreArithmeticNs3878) : 𝓞 L :=
  core_arithmetic_iff_lem_206 b x - π * core_arithmetic_iff_lem_206 b y

def IsLogNeZeroPred (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q CoreArithmeticNs3878 : ℕ} (x : convexMeasureDef_696 D q)
    (y : convexMeasureDef_696 D CoreArithmeticNs3878) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (idealDef_164 b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (idealDef_164 b π x y))

def IsIdealPropPred28 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω CoreArithmeticNs3878 t : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → core_arithmetic_iff_lem_206 b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      core_arithmetic_iff_lem_206 b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < CoreArithmeticNs3878

namespace CombinatoricsGraphNs1082

theorem combinatorics_graph_iff_lem_200 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ IsMatrixLinearIffPred78 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold IsMatrixLinearIffPred78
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

theorem combinatorics_graph_iff_lem_8 {r v Ω : ℤ} (h_step_hyp_61992 : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) h_step_hyp_61992).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ h_step_hyp_61992.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem abs_le_lem_1690 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ coreArithmeticDef_548 b u := by
  have h : (b.repr u j).natAbs ≤ coreArithmeticDef_548 b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem combinatorics_graph_le_of_abs_lem_2 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : coreArithmeticDef_548 b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem combinatorics_graph_eq_lem_4044 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {CoreArithmeticNs3878 : ℕ} [NeZero CoreArithmeticNs3878] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < CoreArithmeticNs3878) : core_arithmetic_iff_lem_206 b (zmodDef_370 b CoreArithmeticNs3878 w) = w := by
  refine b.ext_elem fun j => ?_
  rw [artin_galois_eq_lem_6138]
  simp only [zmodDef_370]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem card_zmod_eq_lem_44 {CoreArithmeticNs3878 : ℕ} [NeZero CoreArithmeticNs3878] (j : D) (S : Finset (ZMod CoreArithmeticNs3878)) :
    (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => y j ∈ S).card * CoreArithmeticNs3878 = S.card * CoreArithmeticNs3878 ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod CoreArithmeticNs3878))) j S) := by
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
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod CoreArithmeticNs3878))) j S k).card =
      if k = j then S.card else CoreArithmeticNs3878 := by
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

theorem card_zmod_le_lem_42 (CoreArithmeticNs3878 : ℕ) [NeZero CoreArithmeticNs3878] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod CoreArithmeticNs3878)).filter fun k => (k.val : ℝ) < r ∨ (CoreArithmeticNs3878 : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have matrix_linear_eq_zero_lem_508 : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod CoreArithmeticNs3878)).filter
      fun k => (k.val : ℝ) < r ∨ (CoreArithmeticNs3878 : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (CoreArithmeticNs3878 - m) CoreArithmeticNs3878 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h matrix_linear_eq_zero_lem_508
      exact_mod_cast this
    · right
      have h' : (CoreArithmeticNs3878 : ℝ) ≤ k.val + m := by linarith
      have h'' : CoreArithmeticNs3878 ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective CoreArithmeticNs3878)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (CoreArithmeticNs3878 - m) CoreArithmeticNs3878)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod CoreArithmeticNs3878)).filter
      fun k => (k.val : ℝ) < r ∨ (CoreArithmeticNs3878 : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod CoreArithmeticNs3878)).filter
      fun k => (k.val : ℝ) < r ∨ (CoreArithmeticNs3878 : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end CombinatoricsGraphNs1082

theorem combinatorics_graph_prop_of_ideal_norm_ideal_lem_2 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : MatrixLinearBoxNs b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (h_step_hyp_36930 : 𝔫 ≠ ⊥) (h_ideal_le_hyp_16 : 𝔫 ≤ Ideal.span {π}) {PolynomialRingsNs748 : ℝ}
    (h_le_hyp_3060 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ PolynomialRingsNs748) (h_le_hyp_9978 : 1 ≤ PolynomialRingsNs748) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (h_lt_hyp_56 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * PolynomialRingsNs748 ≤ t) (h_card_eq_hyp_62 : 2 * t < Ω) {q CoreArithmeticNs3878 : ℕ} [NeZero CoreArithmeticNs3878] (x : convexMeasureDef_696 D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let h_step_hyp_53426 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ h_step_hyp_53426 ∧
      (∀ l, IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x l →
        s ≤ (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => IsLogNeZeroPred b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => IsLogNeZeroPred b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ h_step_hyp_53426) ∧
      (((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 =>
          ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D := by
  intro s h_step_hyp_53426
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have val_fld_4070 : Ideal.absNorm 𝔫 ≠ 0 := fun h => h_step_hyp_36930 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero val_fld_4070
  have h_step_hyp_61992 : 0 < Ω := by omega
  have h_lt_hyp_2172 : (0 : ℤ) < Ω := by exact_mod_cast h_step_hyp_61992
  have h_lt_hyp_642 : (2 : ℝ) * t < Ω := by exact_mod_cast h_card_eq_hyp_62
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_le_hyp_11542 : PolynomialRingsNs748 ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left h_le_hyp_3060 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have h_step_hyp_47464 : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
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
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ matrix_linear_exists_lem_1318 (by linarith) k
    have h_step_hyp_5882 : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_right p2 matrix_linear_exists_lem_1318
    have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_right p1 hB0
    have matrix_linear_ne_zero_lem_334 : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_5882
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ h_step_hyp_53426 := by
    have h_ideal_norm_ideal_lt_hyp_16 : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ h_step_hyp_53426 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold IsIdealPropPred28 at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => IsLogNeZeroPred b π 𝔫 Ω x y = (v, a)).card =
        ((IsMatrixLinearIffPred78 b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => idealDef_164 b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [IsLogNeZeroPred, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(CombinatoricsGraphNs1082.combinatorics_graph_iff_lem_200 b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (CombinatoricsGraphNs1082.combinatorics_graph_iff_lem_8 h_lt_hyp_2172).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro core_arithmetic_le_lem_1694 _ y2 _ h
        simp only [idealDef_164] at h
        have h' : π * core_arithmetic_iff_lem_206 b core_arithmetic_le_lem_1694 = π * core_arithmetic_iff_lem_206 b y2 := by linear_combination -h
        exact inj_eq_lem_170 b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have prod_prop_lem := (CombinatoricsGraphNs1082.combinatorics_graph_iff_lem_200 b _ Ω z).mp hz'.1
        beta_reduce at prod_prop_lem
        have artin_galois_eq_lem_782 : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z artin_galois_eq_lem_782)
        have hw' : core_arithmetic_iff_lem_206 b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(prod_prop_lem j).1], by linarith [(prod_prop_lem j).2]⟩) hw'
        have h_norm_lt_hyp_44 : idealDef_164 b π x (zmodDef_370 b CoreArithmeticNs3878 w) = z := by
          rw [idealDef_164, CombinatoricsGraphNs1082.combinatorics_graph_eq_lem_4044 b w hwb]
          linear_combination hw'
        refine ⟨zmodDef_370 b CoreArithmeticNs3878 w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), h_norm_lt_hyp_44⟩
        simp only [IsLogNeZeroPred, h_norm_lt_hyp_44]
        refine Prod.ext (funext fun j => (CombinatoricsGraphNs1082.combinatorics_graph_iff_lem_8 h_lt_hyp_2172).mpr (prod_prop_lem j)) artin_galois_eq_lem_782
    rw [key]
    have mvpoly_poly_ideal_exists_lem_42 := hb.ideal_norm_ideal_card_le_lem_8 h_step_hyp_36930 a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.ideal_norm_ideal_card_le_lem_10 h_step_hyp_36930 a' (fun j => (Ω : ℤ) * v j) Ω t hct h_card_eq_hyp_62.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr mvpoly_poly_ideal_exists_lem_42⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have h_le_hyp_9462 : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨MatrixLinearNs1520, h_nat_deg_hyp_62⟩ : ∃ MatrixLinearNs1520 : Finset (ZMod CoreArithmeticNs3878), MatrixLinearNs1520 = (Finset.univ : Finset (ZMod CoreArithmeticNs3878)).filter
        fun k => (k.val : ℝ) < r ∨ (CoreArithmeticNs3878 : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have h_step_hyp_23802 : ∀ y : convexMeasureDef_696 D CoreArithmeticNs3878, ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y) → ∃ j, y j ∈ MatrixLinearNs1520 := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold IsIdealPropPred28
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [IsLogNeZeroPred] at hz
        have h2 := h_ideal_le_hyp_16 (Ideal.Quotient.eq.mp hz)
        have e : core_arithmetic_iff_lem_206 b x - z = π * core_arithmetic_iff_lem_206 b y - (z - idealDef_164 b π x y) := by simp only [idealDef_164]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [IsLogNeZeroPred] at hz
        have hmul : π * (w - core_arithmetic_iff_lem_206 b y) = idealDef_164 b π x y - z := by
          simp only [idealDef_164]
          linear_combination -hw
        have core_arithmetic_mem_lem_832 := hb.core_arithmetic_le_lem_4376 hπ h_lt_hyp_56 hmul
        have h_step_hyp_21172 : coreArithmeticDef_548 b (idealDef_164 b π x y - z) ≤ Ω + t := by
          refine CombinatoricsGraphNs1082.combinatorics_graph_le_of_abs_lem_2 b _ _ fun k => ?_
          have schemes_curves_mem_lem_272 := (CombinatoricsGraphNs1082.combinatorics_graph_iff_lem_8 h_lt_hyp_2172 (r := b.repr (idealDef_164 b π x y) k)).mp rfl
          have core_arithmetic_eq_lem_1694 := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [schemes_curves_mem_lem_272.1, schemes_curves_mem_lem_272.2, core_arithmetic_eq_lem_1694.1, core_arithmetic_eq_lem_1694.2]
        have h_log_hyp_186 : (coreArithmeticDef_548 b (idealDef_164 b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast h_step_hyp_21172
        have h_le_hyp_5290 : (coreArithmeticDef_548 b (w - core_arithmetic_iff_lem_206 b y) : ℝ) ≤ r := by
          rw [hr]
          calc (coreArithmeticDef_548 b (w - core_arithmetic_iff_lem_206 b y) : ℝ) ≤ c ^ 3 * R * coreArithmeticDef_548 b (idealDef_164 b π x y - z) := core_arithmetic_mem_lem_832
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left h_log_hyp_186 (by positivity)
        have hj := (CombinatoricsGraphNs1082.abs_le_lem_1690 b (w - core_arithmetic_iff_lem_206 b y) j).trans h_le_hyp_5290
        rw [map_sub, Finsupp.sub_apply, artin_galois_eq_lem_6138] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [h_nat_deg_hyp_62, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (CoreArithmeticNs3878 : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 =>
        ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => y j ∈ MatrixLinearNs1520 := by
      intro y hy
      obtain ⟨j, hj⟩ := h_step_hyp_23802 y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_exists_hyp_264 : (0 : ℝ) < CoreArithmeticNs3878 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne CoreArithmeticNs3878)
    have hcol : ∀ j, ((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => y j ∈ MatrixLinearNs1520).card : ℝ) =
        MatrixLinearNs1520.card * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878 := by
      intro j
      rw [eq_div_iff h_exists_hyp_264.ne']
      exact_mod_cast CombinatoricsGraphNs1082.card_zmod_eq_lem_44 j MatrixLinearNs1520
    have hSc : (MatrixLinearNs1520.card : ℝ) ≤ 2 * r + 2 := by
      rw [h_nat_deg_hyp_62]
      exact CombinatoricsGraphNs1082.card_zmod_le_lem_42 CoreArithmeticNs3878 hr0
    have hsum : (((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 =>
        ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (MatrixLinearNs1520.card * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878) := by
      calc (((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 =>
            ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 => y j ∈ MatrixLinearNs1520).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (MatrixLinearNs1520.card * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878 := by positivity
    have h_eq_hyp_1426 : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left h_le_hyp_9462 (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * MatrixLinearNs1520.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * MatrixLinearNs1520.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : convexMeasureDef_696 D CoreArithmeticNs3878 =>
          ¬ IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (MatrixLinearNs1520.card * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878) := hsum
      _ = (Fintype.card D * MatrixLinearNs1520.card) * ((CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((CoreArithmeticNs3878 : ℝ) ^ Fintype.card D / CoreArithmeticNs3878) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 * (CoreArithmeticNs3878 : ℝ) ^ Fintype.card D := by ring

end CoreArithmeticNs1298
end AnalyticZeroFree.Field
