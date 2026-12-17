module

public import Proofs.Measure.MeasurePrimeEventually2
public import Proofs.Measure.MeasureIntegralTendsto3
public import Proofs.Measure.MeasureSubgroupFilter4
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Measure.MeasureIntegrableIntegral8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

section Exact
variable {L : Type*} [aux_sym_7861 L]
private theorem aux_iff_lem_677 {z : aux_sym_6440 L} {R : ℝ} : aux_sym_740 z R ↔ z.AuxNs381 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem aux_sym_740.mono {z : aux_sym_6440 L} {R R' : ℝ} (h : aux_sym_740 z R) (hR : R ≤ R') : aux_sym_740 z R' :=
  aux_iff_lem_677.2 ((aux_iff_lem_677.1 h).mono hR)
theorem aux_sym_740.aux_le_lem_111 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (hL : aux_sym_127 L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [aux_sym_7861.val_bot, ← aux_sym_127, hL] at e
  exact one_ne_zero e
theorem aux_sym_740.aux_sym_9458 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (hL : aux_sym_127 L = 1) : aux_sym_2804 z ≤ R ∧ |z.aux_sym_181| ≤ R :=
  have le := (aux_iff_lem_677.1 h).aux_sym_9458 (h.aux_le_lem_111 hL) hL.le
  ⟨le, (aux_sym_6440.aux_le_lem_4862 hL z).trans le⟩
theorem aux_sym_740.smul {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (c : ℝ≥0) : aux_sym_740 (c • z) (c * R) :=
  aux_iff_lem_677.2 ((aux_iff_lem_677.1 h).smul c)
theorem aux_sym_740.aux_sym_366 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (c : ℝ) : aux_sym_740 (z.aux_sym_366 c) (R + |c|) :=
  ⟨(aux_iff_lem_677.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem aux_sym_740.box {y z : aux_sym_6440 L} {R R' : ℝ} (h : aux_sym_740 y R) (h' : aux_sym_740 z R') :
    aux_sym_740 (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := aux_sym_6440.aux_le_lem_6193 y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [aux_sym_6440.aux_lem_27740]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem of_nnreal_lem_88 (a : ℝ≥0) (z : aux_sym_6440 L) : aux_sym_740 (z.aux_decl_133 a) a := aux_iff_lem_677.2 (z.of_nnreal_lem_371 a)
theorem aux_sym_740.aux_eq_lem_10710 {z : aux_sym_6440 L} {a : ℝ≥0} (h : aux_sym_740 z a) : z.aux_decl_133 a = z := (aux_iff_lem_677.1 h).aux_eq_lem_10710
theorem dist_le_lem_184 (hL : aux_sym_127 L = 1) (y : aux_sym_6440 L) {x : aux_sym_6440 L} (hx : x.aux_sym_181 = 0) :
    dist y.aux_sym_2728 x ≤ dist y x ∧ |y.aux_sym_181| ≤ dist y x := by
  have e : x.aux_sym_2728 = x := by rw [aux_sym_6440.aux_sym_2728, hx, neg_zero, aux_sym_6440.aux_eq_lem_6083]
  exact ⟨by simpa only [e] using aux_sym_6440.dist_le_lem_184 hL y x, by simpa only [hx, sub_zero] using aux_sym_6440.dist_le_lem_339 hL y x⟩

private theorem aux_le_lem_4091 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem AuxNs3858.dist_of_nnreal_lem_2 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} (h : AuxNs3858 x) {σ : ℝ} (hσ : aux_sym_2804 x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.aux_decl_133 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast aux_le_lem_1002 k
  have := aux_sym_6881 x
  calc dist x (x.aux_decl_133 a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.aux_decl_3 := aux_sym_6440.integral_dist_eq_of_nnreal_lem a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.aux_decl_3 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (aux_le_lem_4091 ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem aux_le_lem_8110 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem eventually_dist_le_lem_2 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0), AuxNs3858 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * aux_sym_2804 x ≤ a → dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_lem_13, eventually_le_lem_51 1 (4 * c), eventually_lt_lem_7] with s ⟨ht, hl, aux_sym_5952⟩ h_step_21458 ⟨_, _, aux_sym_1530, _⟩ L _ x a hx ha hσ
  have h_step_17229 : 0 < s.lam := by linarith
  have h_step_35628 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := aux_iff_lem_479.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (aux_sym_6881 x))
    have range : aux_sym_740 x (0 : ℝ≥0) := zero ▸ ⟨aux_sym_6440.aux_eq_lem_12571 (by simp), fun _ => aux_sym_6440.aux_eq_lem_3421⟩
    rw [range.aux_eq_lem_10710, dist_self]
    exact (aux_sym_1530 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (aux_sym_1530 c).le two_ne_zero).1 ?_
  calc dist x (x.aux_decl_133 a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * aux_sym_2804 x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist_of_nnreal_lem_2 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact aux_le_lem_8110 ht pos (aux_sym_6881 x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log h_step_35628]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_step_21458
    _ = s.aux_sym_1530 c ^ 2 := by rw [Sc.aux_sym_1530, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem aux_lem_14043 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3858 (W.F x) := fun k => by
  have law : (W.F x).aux_decl_3 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
    rw [aux_sym_3844.aux_eq_lem_4150, W.aux_eq_lem_13720 h, auxDef_3573, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.aux_eq_zero_lem_665 h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_57]
  exact ⟨(integrable_lem_103 _).const_mul _, (mul_comm _ _).le⟩
theorem of_finset_lem_193 (I : Finset aux_sym_247) : (aux_sym_1917.aux_sym_8411 ⊤ I).AuxNs392 := ⟨I, aux_sym_1917.aux_lem_19386 le_top⟩
end Model
theorem aux_lem_14879 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : AuxNs3858 (aux_sym_9505 W Z) :=
  aux_lem_14043 (aux_lem_15041 h)
theorem eq_of_finset_lem_109 {K : Type} [Field K] {W : AuxStruct53 K} (I : Finset aux_sym_247) :
    AuxNs3858 (finsetDef_215 W I) ∧ aux_sym_2804 (finsetDef_215 W I) ^ 2 = H (aux_sym_9859 I) :=
  ⟨aux_lem_14043 (of_finset_lem_193 I), by rw [(dist_eq_lem_16 (of_finset_lem_244 (W := W) I)).1, aux_eq_lem_12804 (of_finset_lem_335 I).1]⟩
theorem eq_of_nnreal_lem_492 {K : Type} [Field K] {W : AuxStruct53 K} (g : auxDef_4947) (a : ℝ≥0) (u : W.M.F) :
    g • u.aux_decl_133 a = (g • u).aux_decl_133 a := aux_sym_6440.eq_of_nnreal_lem_240 _ (W.fld_1840 g Unit) (W.act.hom g).aux_eq_lem_15408 a u
theorem aux_sym_740.aux_decl_921 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} (Z : aux_sym_1797 → Γ) {u : W.M.F} {R : ℝ}
    (h : aux_sym_740 u R) : aux_sym_740 (aux_decl_921 Z u) R := by
  lift R to ℝ≥0 using h.aux_le_lem_111 W.mass
  have cc := (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2
  have fix : aux_sym_34 Z ((aux_sym_1256.aux_decl_921 Z u).aux_decl_133 R) := fun g hg =>
    (eq_of_nnreal_lem_492 g R _).trans (congrArg _ (AuxNs355.aux_sym_5184 cc u g hg))
  have aux_sym_3679 := (aux_sym_6440.of_nnreal_lem_366 R).dist_le_mul u (aux_sym_1256.aux_decl_921 Z u)
  rw [h.aux_eq_lem_10710, NNReal.coe_one, one_mul] at aux_sym_3679
  rw [aux_sym_1256.aux_decl_921, ← AuxNs355.eq_of_dist_lem cc fix aux_sym_3679]
  exact of_nnreal_lem_88 R _
theorem aux_lem_23010 {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : aux_sym_6440 L} {δ R : ℝ} : (aux_sym_740 u R → aux_sym_740 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) R) ∧
      (auxDef_4865 u δ R → auxDef_4865 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) δ R) :=
  have range : aux_sym_740 u R → aux_sym_740 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (aux_sym_6440.aux_eq_lem_5399 f aux_sym_6589)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem aux_lem_28232 {K : Type} [Field K] {W : AuxStruct53 K} (g : auxDef_4947) {u : W.M.F} {δ R : ℝ} :
    (aux_sym_740 u R → aux_sym_740 (g • u) R) ∧ (auxDef_4865 u δ R → auxDef_4865 (g • u) δ R) :=
  aux_lem_23010 _ (W.fld_1840 g Unit) (W.act.hom g).aux_eq_lem_15408

end aux_sym_4249.aux_sym_1256
