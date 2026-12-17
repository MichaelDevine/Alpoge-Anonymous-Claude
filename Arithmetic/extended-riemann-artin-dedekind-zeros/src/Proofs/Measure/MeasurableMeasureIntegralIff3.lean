module

public import Proofs.Measure.MeasurePrimeEventually5
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureIntegrableIntegral64

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

section Exact
variable {L : Type*} [aux_sym_7861 L]

private theorem aux_iff_lem_677 {z : aux_sym_6440 L} {R : ℝ} : aux_sym_740 z R ↔ z.AuxNs381 R :=
  ⟨fun h => ⟨fun _ ha => top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem aux_sym_740.mono {z : aux_sym_6440 L} {R R' : ℝ} (h : aux_sym_740 z R) (hR : R ≤ R') : aux_sym_740 z R' :=
  aux_iff_lem_677.2 ((aux_iff_lem_677.1 h).mono hR)
theorem aux_sym_740.aux_le_lem_111 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (hL : aux_sym_127 L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show aux_sym_127 L = 0 by rw [aux_sym_127, e, aux_sym_7861.val_bot]))
theorem aux_sym_740.aux_sym_9458 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (hL : aux_sym_127 L = 1) :
    aux_sym_2804 z ≤ R ∧ |z.aux_sym_181| ≤ R := by
  have hn := (aux_iff_lem_677.1 h).aux_sym_9458 (h.aux_le_lem_111 hL) hL.le
  exact ⟨hn, (aux_sym_6440.aux_le_lem_4862 hL z).trans hn⟩
theorem aux_sym_740.smul {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (c : ℝ≥0) : aux_sym_740 (c • z) (c * R) :=
  aux_iff_lem_677.2 ((aux_iff_lem_677.1 h).smul c)
theorem aux_sym_740.aux_sym_366 {z : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 z R) (c : ℝ) :
    aux_sym_740 (z.aux_sym_366 c) (R + |c|) := by
  refine ⟨?_, fun a ha => ?_⟩ <;> rw [aux_sym_6440.aux_sym_3903]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
theorem aux_sym_740.box {y z : aux_sym_6440 L} {R R' : ℝ} (h : aux_sym_740 y R) (h' : aux_sym_740 z R') :
    aux_sym_740 (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha => bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using aux_sym_6440.aux_le_lem_6193 y z (-R) (-R')
  refine (aux_sym_6440.aux_le_lem_1601 (z := aux_sym_6440.const (R + R')) (fun b c => ?_) a).trans
    (aux_sym_6440.aux_eq_lem_3421 ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [aux_sym_6440.aux_eq_lem_12571 (by linarith : b + c ≤ R + R')]
theorem of_nnreal_lem_88 (a : ℝ≥0) (z : aux_sym_6440 L) : aux_sym_740 (z.aux_decl_133 a) a :=
  aux_iff_lem_677.2 (aux_sym_6440.of_nnreal_lem_371 z a)
theorem aux_sym_740.aux_eq_lem_10710 {z : aux_sym_6440 L} {a : ℝ≥0} (h : aux_sym_740 z a) : z.aux_decl_133 a = z :=
  (aux_iff_lem_677.1 h).aux_eq_lem_10710
theorem dist_le_lem_184 (hL : aux_sym_127 L = 1) (y : aux_sym_6440 L) {x : aux_sym_6440 L} (hx : x.aux_sym_181 = 0) :
    dist y.aux_sym_2728 x ≤ dist y x ∧ |y.aux_sym_181| ≤ dist y x := by
  have hc : x.aux_sym_2728 = x := by rw [aux_sym_6440.aux_sym_2728, hx, neg_zero, aux_sym_6440.aux_eq_lem_6083]
  have d := aux_sym_6440.dist_le_lem_184 hL y x
  have e := aux_sym_6440.dist_eq_lem_100 hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.aux_sym_2728 x)]) dist_nonneg⟩
private theorem aux_le_lem_4091 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
theorem AuxNs3858.dist_of_nnreal_lem_2 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} (h : AuxNs3858 x) {σ : ℝ} (hσ : aux_sym_2804 x ≤ σ)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.aux_decl_133 a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, h_step_53725⟩ := h k
  rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.aux_decl_3 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (.of_forall (aux_le_lem_4091 ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine h_step_53725.trans (mul_le_mul ?_ (pow_le_pow_left₀ (aux_sym_6881 x) hσ _)
          (pow_nonneg (aux_sym_6881 x) _) (by positivity))
        exact_mod_cast aux_le_lem_1002 k
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring
private theorem aux_le_lem_8110 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) : (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hn : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hs
  have hr : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg σ), mul_nonneg (by linarith : 0 ≤ t - 2)
      (sq_nonneg σ), mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg a)]
  refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
  rw [← Real.exp_nat_mul, mul_neg_one, Real.exp_le_exp, neg_le_neg_iff]
  exact Nat.le_ceil t
theorem eventually_dist_le_lem_2 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) (a : ℝ≥0),
    AuxNs3858 x → (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * aux_sym_2804 x ≤ a → dist x (x.aux_decl_133 a) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_lem_13, eventually_le_lem_51 1 (4 * c)] with s hs aux_sym_5952
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := hs
  intro L _ x a hx hac hxa
  have hp : 0 < s.lam ^ c := pow_pos (by linarith) c
  have hti : 0 ≤ s.aux_sym_1530 c := by rw [Sc.aux_sym_1530, inv_pow]; positivity
  rcases eq_or_ne a 0 with rfl | ha
  · rw [NNReal.coe_zero] at hxa
    obtain rfl : x = 0 := dist_eq_zero.1
      (by nlinarith [aux_sym_6881 x, Real.sqrt_pos.2 (by linarith : 0 < s.t)] : aux_sym_2804 x = 0)
    have hz : aux_sym_740 (0 : aux_sym_6440 L) ((0 : ℝ≥0) : ℝ) := ⟨by simp [aux_sym_6440.aux_sym_8603],
      fun b hb => by simp [aux_sym_6440.aux_sym_8603, not_le.2 (by simpa using hb : (0 : ℝ) < b)]⟩
    rwa [hz.aux_eq_lem_10710, dist_self]
  have ha' : 0 < a := pos_iff_ne_zero.2 ha
  have hd := (AuxNs3858.dist_of_nnreal_lem_2 hx le_rfl ha' (Nat.lt_ceil.2 (by simp; linarith))).trans
    (mul_le_mul_of_nonneg_left (aux_le_lem_8110 ht ha' (aux_sym_6881 x) hxa) (sq_nonneg _))
  have h_step_15765 : 0 < s.J := by linarith
  rw [Sc.t, Real.exp_neg, Real.exp_log h_step_15765] at hd
  refine (sq_le_sq₀ dist_nonneg hti).1 (hd.trans ?_)
  rw [show s.lam ^ (4 * c) = (s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2 by ring] at aux_sym_5952
  calc _ ≤ (s.lam ^ c) ^ 2 * ((s.lam ^ c) ^ 2 * (s.lam ^ c) ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ a.2 hac 2) (inv_anti₀ (by positivity) (by linarith))
          (inv_nonneg.2 h_step_15765.le) (sq_nonneg _)
    _ = s.aux_sym_1530 c ^ 2 := by
        rw [Sc.aux_sym_1530, inv_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul,
          inv_pow]

end Exact

section Model
variable {K : Type} [Field K] {W : AuxStruct53 K}

theorem aux_lem_14043 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3858 (W.F x) := by
  have hn := (W.aux_eq_zero_lem_665 h).2
  have hm : AEMeasurable (fun z : ℝ => x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have h_step_25479 : (W.F x).aux_decl_3 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z :=
    aux_sym_6440.aux_eq_lem_9475 _ fun b => by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.aux_eq_lem_13720 h b).symm
  intro k
  rw [h_step_25479, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_lem_103 (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, integral_eq_lem_57, mul_comm]
theorem of_finset_lem_193 (I : Finset aux_sym_247) : (aux_sym_1917.aux_sym_8411 ⊤ I).AuxNs392 := ⟨I, aux_sym_1917.aux_lem_19386 le_top⟩
theorem aux_lem_14879 {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : AuxNs3858 (aux_sym_9505 W Z) := aux_lem_14043 (aux_lem_15041 h)
theorem eq_of_finset_lem_109 (I : Finset aux_sym_247) : AuxNs3858 (finsetDef_215 W I) ∧ aux_sym_2804 (finsetDef_215 W I) ^ 2 = H (aux_sym_9859 I) := by
  refine ⟨aux_lem_14043 (of_finset_lem_193 I), ?_⟩
  have hl : Loc (aux_sym_9859 I) := ⟨I, by intro ω ω' hω; exact funext fun n => hω n n.2⟩
  rw [← aux_eq_lem_12804 (W := W) hl, aux_sym_9505, eq_of_finset_lem_348]
  exact congrArg (· ^ 2) (dist_eq_lem_16 (W.of_finset_lem_219 I)).1
theorem eq_of_nnreal_lem_492 (g : auxDef_4947) (a : ℝ≥0) (u : W.M.F) : g • u.aux_decl_133 a = (g • u).aux_decl_133 a :=
  aux_sym_3844.aux_eq_lem_10418 (W.act.hom g) (W.fld_1840 g Unit) a u
theorem aux_sym_740.aux_decl_921 {Γ : Type} (Z : aux_sym_1797 → Γ) {u : W.M.F} {R : ℝ} (h : aux_sym_740 u R) :
    aux_sym_740 (aux_decl_921 Z u) R := by
  have hc : AuxNs355.AuxNs2133 {y : W.M.F | aux_sym_34 Z y} := (aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2
  lift R to ℝ≥0 using h.aux_le_lem_111 W.mass
  have hp : aux_sym_34 Z (aux_sym_1256.aux_decl_921 Z u) := AuxNs355.aux_sym_5184 hc u
  have hmem : (aux_sym_1256.aux_decl_921 Z u).aux_decl_133 R ∈ {y : W.M.F | aux_sym_34 Z y} := fun g hg => by
    rw [eq_of_nnreal_lem_492, hp g hg]
  have hd : dist u ((aux_sym_1256.aux_decl_921 Z u).aux_decl_133 R) ≤ dist u (aux_sym_1256.aux_decl_921 Z u) := by
    have := (aux_sym_6440.of_nnreal_lem_366 R).dist_le_mul u (aux_sym_1256.aux_decl_921 Z u)
    rwa [h.aux_eq_lem_10710, NNReal.coe_one, one_mul] at this
  have heq : (aux_sym_1256.aux_decl_921 Z u).aux_decl_133 R = aux_sym_1256.aux_decl_921 Z u := AuxNs355.eq_of_dist_lem hc hmem hd
  rw [← heq]; exact of_nnreal_lem_88 R _
theorem aux_lem_23010 {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] (f : L →o L')
    (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) {u : aux_sym_6440 L} {δ R : ℝ} :
    (aux_sym_740 u R → aux_sym_740 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) R) ∧
      (auxDef_4865 u δ R → auxDef_4865 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) δ R) := by
  have r : aux_sym_740 u R → aux_sym_740 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht u) R := fun h =>
    ⟨by rw [aux_sym_6440.aux_sym_824, h.1, ht], fun a ha => by
      rw [aux_sym_6440.aux_sym_824, h.2 a ha]
      exact aux_sym_7861.aux_eq_lem_16269 (by rw [aux_sym_6589, aux_sym_7861.val_bot])⟩
  exact ⟨r, fun h => ⟨fun a => congrArg f (h.1 a), r h.2⟩⟩
theorem aux_lem_28232 (g : auxDef_4947) {u : W.M.F} {δ R : ℝ} :
    (aux_sym_740 u R → aux_sym_740 (g • u) R) ∧ (auxDef_4865 u δ R → auxDef_4865 (g • u) δ R) :=
  aux_lem_23010 _ (W.fld_1840 g Unit) ((W.act.hom g).app Unit).map_top'

end Model

end aux_sym_4249.aux_sym_1256
